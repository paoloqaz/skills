#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.9"
# ///
"""Gate, search, and read a batch of GitHub repos in one call.

Needs only Python's standard library and git, and calls no rate-limited API.
Each stage tries its sources in order and moves to the next when one fails
or returns data that fails validation.

  gate:   ecosystems (repos.ecosyste.ms), page (the github.com repo page and
          commit feed)
  search: clone (shallow/blobless clone with git ls-tree and git grep, or
          Python re when git lacks PCRE), sourcegraph (sourcegraph.com search)
  show:   githubusercontent (raw.githubusercontent.com), sourcegraph (raw
          files), with the last commit that touched the file, from its commit feed

Patterns must be valid in both RE2 and PCRE, such as '\\bmedia_?type\\b'.
Searching may clone into a temp folder, which the script deletes before it exits;
read the files you need with --show.

    survey.py owner/repo ... --files [--path '\\.md$'] [--exclude 'test'] [--top 20]
    survey.py owner/repo ... -p media='\\bmedia_?type\\b' -p mime='\\bmime_?type\\b' \\
        [--path '\\.py$'] [--exclude 'test'] [--ignore-case] [--top 5] [--skip SOURCE]
    survey.py --show owner/repo@sha:path [--show ...]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import ssl
import stat
import subprocess
import sys
import tempfile
import threading
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, NamedTuple, Optional

GATE_SOURCES = ("ecosystems", "page")
SEARCH_SOURCES = ("clone", "sourcegraph")
SHOW_URLS = {
    "githubusercontent": "https://raw.githubusercontent.com/{repo}/{sha}/{path}",
    "sourcegraph": "https://sourcegraph.com/github.com/{repo}@{sha}/-/raw/{path}",
}
VALID_SKIP = frozenset((*GATE_SOURCES, *SEARCH_SOURCES, *SHOW_URLS))

TIMEOUT_SECONDS = 60
CLONE_TIMEOUT_SECONDS = 180
ECOSYSTEMS_MAX_STALENESS = timedelta(days=14)
BLOBLESS_PATH_LIMIT = 200
CAT_FILE_BATCH_SIZE = 200
MAX_PYTHON_BLOB_BYTES = 10 * 1024 * 1024
DEFAULT_FILES_TOP = 20
DEFAULT_MATCH_TOP = 5

GIT_ENV = {**os.environ, "GIT_TERMINAL_PROMPT": "0", "GCM_INTERACTIVE": "never"}
REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z")
SHA_RE = re.compile(r"^[A-Za-z0-9._-]+\Z")


class SourceError(Exception):
    """A source failed, or returned data that does not pass validation."""


class Gate(NamedTuple):
    source: str
    stars: int
    archived: bool
    activity: Optional[datetime]  # latest push or commit to the default branch


class Search(NamedTuple):
    sha: str
    files: Optional[list[str]]  # sorted matching paths when --files is requested
    counts: dict[str, dict[str, int]]  # pattern label -> {path: matching lines}


class Patterns(NamedTuple):
    items: list[tuple[str, str]]  # [(label, regex)]
    files: bool
    path: str
    exclude: str
    ignore_case: bool
    path_re: Optional[re.Pattern[str]]
    exclude_re: Optional[re.Pattern[str]]

    def keeps(self, path: str) -> bool:
        if self.path_re and not self.path_re.search(path):
            return False
        return not (self.exclude_re and self.exclude_re.search(path))


# a python.org install on macOS ships without CA certificates until its installer step runs
SYSTEM_CA_BUNDLES = (
    "/etc/ssl/cert.pem",
    "/etc/ssl/certs/ca-certificates.crt",
    "/etc/pki/tls/certs/ca-bundle.crt",
    "/etc/ssl/ca-bundle.pem",
)


def tls_context() -> ssl.SSLContext:
    context = ssl.create_default_context()
    if not context.cert_store_stats()["x509_ca"]:
        for bundle in SYSTEM_CA_BUNDLES:
            if os.path.exists(bundle):
                context.load_verify_locations(cafile=bundle)
                break
    return context


TLS_CONTEXT = tls_context()
_PCRE_LOCK = threading.Lock()
_PCRE_SUPPORTED: Optional[bool] = None


def valid_repo(repo: str) -> bool:
    if not REPO_RE.match(repo):
        return False
    owner, name = repo.split("/", 1)
    return (
        owner not in (".", "..")
        and name not in (".", "..")
        and not owner.startswith("-")
        and not name.startswith("-")
    )


def valid_sha(sha: str) -> bool:
    return bool(SHA_RE.match(sha)) and sha not in (".", "..") and not sha.startswith("-")


def _chmod_retry(func: Any, path: str, _exc: Any) -> None:
    try:
        os.chmod(path, stat.S_IWRITE | stat.S_IREAD)
        func(path)
    except OSError:
        pass


def rmtree_force(path: Path) -> None:
    """Remove a directory tree including read-only pack files created by git on Windows."""
    if not path.exists():
        return
    if sys.version_info >= (3, 12):
        shutil.rmtree(path, onexc=_chmod_retry)
    else:
        shutil.rmtree(path, onerror=_chmod_retry)


def fetch(url: str) -> Optional[bytes]:
    """GET a URL; None on 404, SourceError on any other failure."""
    request = urllib.request.Request(url, headers={"User-Agent": "ask-top-repos"})
    try:
        with urllib.request.urlopen(request, timeout=TIMEOUT_SECONDS, context=TLS_CONTEXT) as response:
            return response.read()
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return None
        raise SourceError(f"HTTP {error.code} from {url}") from error
    except OSError as error:
        raise SourceError(f"{error} from {url}") from error


def parse_time(text: Any) -> datetime:
    if not isinstance(text, str) or not text:
        raise SourceError(f"invalid timestamp: {text!r}")
    normalized = text.replace("Z", "+00:00")
    # Python 3.9/3.10 fromisoformat accepts only 3- or 6-digit fractional seconds.
    normalized = re.sub(r"\.(\d+)", lambda match: "." + (match.group(1) + "000000")[:6], normalized)
    try:
        parsed = datetime.fromisoformat(normalized)
    except ValueError as error:
        raise SourceError(f"invalid timestamp {text!r}: {error}") from error
    if parsed.tzinfo is None:
        raise SourceError(f"timestamp lacks timezone: {text!r}")
    return parsed


def _git_subcmd(args: list[str]) -> str:
    i = 0
    while i < len(args):
        arg = args[i]
        if arg in ("-C", "-c"):
            i += 2
            continue
        if arg.startswith("-"):
            i += 1
            continue
        return arg
    return "git"


def git(args: list[str], timeout: float = TIMEOUT_SECONDS, no_match_ok: bool = False) -> str:
    subcmd = _git_subcmd(args)
    try:
        result = subprocess.run(
            ["git", *args],
            env=GIT_ENV,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as error:
        raise SourceError(f"git {subcmd} timed out after {timeout}s") from error
    except OSError as error:
        raise SourceError(f"git: {error}") from error
    # git grep exits 1 when nothing matches, which is an answer, not a failure
    if result.returncode and not (no_match_ok and result.returncode == 1):
        raise SourceError(f"git {subcmd}: {result.stderr.strip()[:200]}")
    return result.stdout


def git_bytes(
    args: list[str],
    timeout: float = TIMEOUT_SECONDS,
    input_data: Optional[bytes] = None,
    no_match_ok: bool = False,
) -> bytes:
    subcmd = _git_subcmd(args)
    kwargs: dict[str, Any] = {"env": GIT_ENV, "capture_output": True, "timeout": timeout}
    if input_data is None:
        kwargs["stdin"] = subprocess.DEVNULL
    else:
        kwargs["input"] = input_data
    try:
        result = subprocess.run(["git", *args], **kwargs)
    except subprocess.TimeoutExpired as error:
        raise SourceError(f"git {subcmd} timed out after {timeout}s") from error
    except OSError as error:
        raise SourceError(f"git: {error}") from error
    if result.returncode and not (no_match_ok and result.returncode == 1):
        stderr = result.stderr.decode("utf-8", errors="replace").strip()[:200]
        raise SourceError(f"git {subcmd}: {stderr}")
    return result.stdout


def supports_pcre() -> bool:
    """Probe once whether the installed git supports -P (stock macOS git may not)."""
    global _PCRE_SUPPORTED
    with _PCRE_LOCK:
        if _PCRE_SUPPORTED is None:
            script = Path(__file__).resolve()
            try:
                result = subprocess.run(
                    ["git", "grep", "--no-index", "-P", "-q", "-e", "a", script.name],
                    cwd=str(script.parent),
                    env=GIT_ENV,
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=TIMEOUT_SECONDS,
                )
                _PCRE_SUPPORTED = result.returncode in (0, 1)
            except (OSError, subprocess.TimeoutExpired):
                _PCRE_SUPPORTED = False
        return _PCRE_SUPPORTED


# Gate sources: each returns a Gate, None when it does not know the repo, or raises SourceError.


def gate_ecosystems(repo: str) -> Optional[Gate]:
    body = fetch(f"https://repos.ecosyste.ms/api/v1/hosts/GitHub/repositories/{urllib.parse.quote(repo, safe='')}")
    if body is None:
        return None
    try:
        data = json.loads(body)
    except ValueError as error:
        raise SourceError(f"ecosystems: invalid JSON: {error}") from error
    if not isinstance(data, dict):
        raise SourceError("ecosystems: response is not a JSON object")
    stars, archived, pushed, synced = (
        data.get(key) for key in ("stargazers_count", "archived", "pushed_at", "last_synced_at")
    )
    if (
        isinstance(stars, bool)
        or not isinstance(stars, int)
        or not isinstance(archived, bool)
        or not pushed
        or not synced
    ):
        raise SourceError("ecosystems: response lacks stars, archived, pushed_at, or last_synced_at")
    if datetime.now(timezone.utc) - parse_time(synced) > ECOSYSTEMS_MAX_STALENESS:
        raise SourceError(f"ecosystems: {repo} last synced {str(synced)[:10]}")
    return Gate("ecosystems", stars, archived, parse_time(pushed))


def feed_updated(url: str) -> Optional[datetime]:
    """Read the newest entry's date from a github.com Atom feed."""
    body = fetch(url)
    entry = re.search(r"<entry>.*?<updated>([^<]+)</updated>", (body or b"").decode("utf-8", "replace"), re.S)
    return parse_time(entry.group(1)) if entry else None


def gate_page(repo: str) -> Optional[Gate]:
    body = fetch(f"https://github.com/{repo}")
    if body is None:
        return None
    page = body.decode("utf-8", errors="replace")
    # the page embeds its repository data as JSON
    stars = re.search(r'"stargazerCount":(\d+)', page)
    archived = re.search(r'"isArchived":(true|false)', page)
    if not stars or not archived:
        raise SourceError("page: no stargazerCount or isArchived")
    activity = feed_updated(f"https://github.com/{repo}/commits.atom")
    return Gate("page", int(stars.group(1)), archived.group(1) == "true", activity)


GATES = {"ecosystems": gate_ecosystems, "page": gate_page}


def gate_repo(repo: str, sources: list[str]) -> tuple[Optional[Gate], list[str]]:
    """Return the first Gate a working source gives, and why earlier sources gave none."""
    misses = []
    for source in sources:
        try:
            gate = GATES[source](repo)
        except SourceError as error:
            misses.append(str(error))
            continue
        if gate is not None:
            return gate, misses
        misses.append(f"{source}: not found")
    return None, misses


def verdict(repo: str, gate: Gate, min_stars: int, window: timedelta) -> tuple[bool, str]:
    summary = f"via {gate.source}, stars={gate.stars}, activity={gate.activity.date() if gate.activity else 'unknown'}"
    if gate.archived:
        return False, f"archived; {summary}"
    if gate.stars < min_stars:
        return False, f"under {min_stars} stars, downloads unchecked; {summary}"
    cutoff = datetime.now(timezone.utc) - window
    if gate.activity is None or gate.activity < cutoff:
        try:
            release = feed_updated(f"https://github.com/{repo}/releases.atom")
        except SourceError:
            release = None
        if release is None or release < cutoff:
            return (
                False,
                f"no commit or release in {window.days} days; {summary}, release={release.date() if release else 'none'}",
            )
        summary += f", release={release.date()}"
    return True, summary


# Search sources: each takes every repo and pattern at once and returns (ok, failed).


def _escape_sg_regex(regex: str) -> str:
    return re.sub(r"(?<!\\)(\\\\)*\/", lambda match: (match.group(1) or "") + r"\/", regex)


def _escape_sg_file(value: str) -> str:
    return re.sub(r"\s", lambda match: "\\" + match.group(0), value)


def sourcegraph_query(repos: list[str], regex: Optional[str], patterns: Patterns) -> dict[str, tuple[str, dict[str, int]]]:
    """Return {repo: (sha, {path: lines})} for the repos with a match.

    When regex is None, runs a type:path query and records 1 per matching path.
    """
    names = {f"github.com/{repo}".lower(): repo for repo in repos}
    mode = "type:path" if regex is None else f"/{_escape_sg_regex(regex)}/"
    query = "repo:^({})$ archived:yes fork:yes case:{} count:all {}".format(
        "|".join(re.escape(name) for name in names), "no" if patterns.ignore_case else "yes", mode
    )
    if patterns.path:
        query += f" file:{_escape_sg_file(patterns.path)}"
    if patterns.exclude:
        query += f" -file:{_escape_sg_file(patterns.exclude)}"
    body = fetch("https://sourcegraph.com/.api/search/stream?" + urllib.parse.urlencode({"q": query, "display": "100000"}))
    if body is None:
        raise SourceError("sourcegraph: search endpoint not found")
    found: dict[str, tuple[str, dict[str, int]]] = {}
    want_type = "path" if regex is None else "content"
    done = False
    text = body.decode("utf-8", errors="replace").replace("\r\n", "\n")
    for block in text.split("\n\n"):
        if not block.strip():
            continue
        event = ""
        data_lines: list[str] = []
        for line in block.split("\n"):
            if line.startswith(":"):
                continue
            if line.startswith("event:"):
                event = line[len("event:"):].lstrip(" ")
            elif line.startswith("data:"):
                data_lines.append(line[len("data:"):].lstrip(" "))
        data = "\n".join(data_lines)
        if event in ("alert", "error"):
            raise SourceError(f"sourcegraph {event}: {data[:200]}")
        if event == "progress":
            try:
                progress = json.loads(data)
                skipped_items = progress.get("skipped", []) if isinstance(progress, dict) else []
            except (ValueError, TypeError, AttributeError) as error:
                raise SourceError(f"sourcegraph: invalid progress payload: {error}") from error
            for skipped in skipped_items:
                reason = skipped.get("reason") if isinstance(skipped, dict) else str(skipped)
                raise SourceError(f"sourcegraph skipped results: {reason}")
        elif event == "done":
            done = True
        elif event == "matches":
            try:
                matches = json.loads(data)
                for match in matches:
                    repo = names.get(match.get("repository", "").lower())
                    if match.get("type") != want_type or repo is None or not patterns.keeps(match["path"]):
                        continue
                    sha, files = found.setdefault(repo, (match["commit"], {}))
                    if match["commit"] != sha:
                        raise SourceError(f"sourcegraph: {repo} answered from two commits")
                    if regex is None:
                        files[match["path"]] = 1
                    else:
                        files[match["path"]] = len({line["lineNumber"] for line in match["lineMatches"]})
            except SourceError:
                raise
            except (ValueError, KeyError, TypeError, AttributeError) as error:
                raise SourceError(f"sourcegraph: invalid matches payload: {error}") from error
    if not done:
        raise SourceError("sourcegraph: stream ended before done")
    return found


def search_sourcegraph(repos: list[str], patterns: Patterns, folder: Path) -> tuple[dict[str, Search], dict[str, str]]:
    tasks: list[tuple[Optional[str], Optional[str]]] = []
    if patterns.files:
        tasks.append((None, None))
    tasks.extend(patterns.items)
    with ThreadPoolExecutor(max_workers=max(1, len(tasks))) as pool:
        answers = list(pool.map(lambda item: sourcegraph_query(repos, item[1], patterns), tasks))
    shas: dict[str, str] = {}
    file_lists: dict[str, list[str]] = {repo: [] for repo in repos}
    counts: dict[str, dict[str, int]] = {repo: {} for repo in repos}
    for (label, _), found in zip(tasks, answers):
        for repo in repos:
            sha, files = found.get(repo, ("", {}))
            if label is None:
                file_lists[repo] = sorted(files)
            else:
                counts[repo][label] = files
            if sha and shas.setdefault(repo, sha) != sha:
                raise SourceError(f"sourcegraph: {repo} answered from two commits")
    results = {
        repo: Search(sha, file_lists[repo] if patterns.files else None, counts[repo])
        for repo, sha in shas.items()
    }
    failed = {
        repo: "no matches returned by sourcegraph (unverified; repo may be unindexed or absent)"
        for repo in repos
        if repo not in shas
    }
    return results, failed


def clone(repo: str, folder: Path, blobless: bool = False, suffix: str = "") -> Path:
    target = folder / (repo.lower().replace("/", "__") + suffix)
    if not target.exists():
        url = f"https://github.com/{repo}.git"
        args = ["clone", "--quiet", "--depth", "1"]
        if blobless:
            args.append("--filter=blob:none")
        args.extend(["--no-checkout", url, str(target)])
        git(args, timeout=CLONE_TIMEOUT_SECONDS)
    return target


def list_blobs(clone_dir: Path) -> list[tuple[str, str, str]]:
    """List (mode, oid, path) for every blob or symlink in HEAD, skipping trees and gitlinks."""
    raw = git_bytes(["-C", str(clone_dir), "ls-tree", "-r", "-z", "HEAD"])
    blobs: list[tuple[str, str, str]] = []
    for record in raw.split(b"\0"):
        if not record:
            continue
        meta, sep, path_bytes = record.partition(b"\t")
        if not sep:
            continue
        parts = meta.split()
        if len(parts) >= 3 and parts[1] == b"blob":
            blobs.append(
                (parts[0].decode("ascii"), parts[2].decode("ascii"), path_bytes.decode("utf-8", errors="replace"))
            )
    return blobs


def chunk_paths(paths: list[str], base_len: int = 0, max_chars: int = 24_000) -> list[list[str]]:
    """Split pathspec args into chunks safe for Windows CreateProcess command-line limits."""
    budget = max(4_000, max_chars - base_len)
    chunks: list[list[str]] = []
    current: list[str] = []
    length = 0
    for path in paths:
        cost = len(path) + 8
        if current and length + cost > budget:
            chunks.append(current)
            current = []
            length = 0
        current.append(path)
        length += cost
    if current:
        chunks.append(current)
    return chunks


def grep_with_git(
    clone_dir: Path, patterns: Patterns, paths: Optional[list[str]] = None
) -> dict[str, dict[str, int]]:
    counts: dict[str, dict[str, int]] = {}
    prefix = b"HEAD:"
    for label, regex in patterns.items:
        base = [
            "--literal-pathspecs",
            "-c",
            "core.quotepath=false",
            "-C",
            str(clone_dir),
            "grep",
            "-I",
            "-c",
            "-z",
            "-P",
        ]
        if patterns.ignore_case:
            base.append("-i")
        base.extend(["-e", regex, "HEAD"])
        base_len = sum(len(arg) + 3 for arg in base)
        path_chunks: list[Optional[list[str]]] = (
            chunk_paths(paths, base_len=base_len) if paths is not None else [None]
        )
        files: dict[str, int] = {}
        for chunk in path_chunks:
            args = base if chunk is None else [*base, "--", *chunk]
            raw = git_bytes(args, no_match_ok=True)
            pos = 0
            while pos < len(raw):
                if not raw.startswith(prefix, pos):
                    nl = raw.find(b"\n", pos)
                    if nl == -1:
                        break
                    pos = nl + 1
                    continue
                nul = raw.find(b"\0", pos + len(prefix))
                if nul == -1:
                    break
                nl = raw.find(b"\n", nul + 1)
                end = len(raw) if nl == -1 else nl
                path = raw[pos + len(prefix) : nul].decode("utf-8", errors="replace")
                hits_bytes = raw[nul + 1 : end].strip()
                pos = len(raw) if nl == -1 else nl + 1
                if patterns.keeps(path):
                    files[path] = int(hits_bytes)
        counts[label] = files
    return counts


def grep_with_python(
    clone_dir: Path, patterns: Patterns, blobs: list[tuple[str, str, str]], is_blobless: bool
) -> dict[str, dict[str, int]]:
    """Portable fallback for git builds without PCRE (-P)."""
    regular = [(oid, path) for mode, oid, path in blobs if mode != "120000"]
    if is_blobless and regular:
        # Prefetch target blobs in one batch per path chunk rather than one round-trip per object.
        base = ["--literal-pathspecs", "-C", str(clone_dir), "grep", "-I", "-l", "-F", "-e", "", "HEAD", "--"]
        base_len = sum(len(arg) + 3 for arg in base)
        for chunk in chunk_paths([path for _, path in regular], base_len=base_len):
            git([*base, *chunk], no_match_ok=True)

    oid_to_paths: dict[str, list[str]] = {}
    for oid, path in regular:
        oid_to_paths.setdefault(oid, []).append(path)

    # Filter out non-blobs and very large files before loading contents into memory.
    eligible_oids: list[str] = []
    oids = list(oid_to_paths)
    for start in range(0, len(oids), CAT_FILE_BATCH_SIZE):
        batch = oids[start : start + CAT_FILE_BATCH_SIZE]
        stdin = "".join(f"{oid}\n" for oid in batch).encode("ascii")
        check_raw = git_bytes(["-C", str(clone_dir), "cat-file", "--batch-check"], input_data=stdin)
        for line in check_raw.decode("ascii", errors="replace").split("\n"):
            parts = line.split()
            if len(parts) >= 3 and parts[1] == "blob" and int(parts[2]) <= MAX_PYTHON_BLOB_BYTES:
                eligible_oids.append(parts[0])

    flags = re.IGNORECASE if patterns.ignore_case else 0
    compiled = [(label, re.compile(regex, flags)) for label, regex in patterns.items]
    counts: dict[str, dict[str, int]] = {label: {} for label, _ in patterns.items}

    for start in range(0, len(eligible_oids), CAT_FILE_BATCH_SIZE):
        batch = eligible_oids[start : start + CAT_FILE_BATCH_SIZE]
        stdin = "".join(f"{oid}\n" for oid in batch).encode("ascii")
        raw = git_bytes(["-C", str(clone_dir), "cat-file", "--batch"], input_data=stdin)
        pos = 0
        while pos < len(raw):
            nl = raw.index(b"\n", pos)
            header = raw[pos:nl].decode("ascii", errors="replace").split()
            pos = nl + 1
            if len(header) < 3 or header[1] != "blob":
                continue
            oid, size = header[0], int(header[2])
            content = raw[pos : pos + size]
            pos += size
            if pos < len(raw) and raw[pos : pos + 1] == b"\n":
                pos += 1
            if b"\0" in content[:8000]:
                continue
            lines = content.decode("utf-8", errors="replace").split("\n")
            if lines and lines[-1] == "":
                lines.pop()
            paths_for_oid = oid_to_paths.get(oid, [])
            for label, regex in compiled:
                hits = sum(1 for line in lines if regex.search(line))
                if hits:
                    for path in paths_for_oid:
                        counts[label][path] = hits
    return counts


def grep_clone(
    clone_dir: Path,
    patterns: Patterns,
    is_blobless: bool = False,
    kept: Optional[list[tuple[str, str, str]]] = None,
) -> Search:
    sha = git(["-C", str(clone_dir), "rev-parse", "HEAD"]).strip()
    if not patterns.items:
        if kept is None and patterns.files:
            kept = [entry for entry in list_blobs(clone_dir) if patterns.keeps(entry[2])]
        files_out = sorted(path for _, _, path in kept) if (patterns.files and kept is not None) else None
        return Search(sha, files_out, {})
    use_pcre = supports_pcre()
    if kept is None and (patterns.files or is_blobless or not use_pcre):
        kept = [entry for entry in list_blobs(clone_dir) if patterns.keeps(entry[2])]
    files_out = sorted(path for _, _, path in kept) if (patterns.files and kept is not None) else None
    if kept is not None and not kept:
        return Search(sha, files_out, {label: {} for label, _ in patterns.items})
    if use_pcre:
        paths = [path for mode, _, path in kept if mode != "120000"] if (is_blobless and kept is not None) else None
        counts = grep_with_git(clone_dir, patterns, paths=paths)
    else:
        assert kept is not None
        counts = grep_with_python(clone_dir, patterns, kept, is_blobless=is_blobless)
    return Search(sha, files_out, counts)


def search_clone_repo(repo: str, patterns: Patterns, folder: Path) -> Search:
    if patterns.files and not patterns.items:
        clone_dir = clone(repo, folder, blobless=True)
        return grep_clone(clone_dir, patterns, is_blobless=True)
    if patterns.path:
        clone_dir = clone(repo, folder, blobless=True)
        kept = [entry for entry in list_blobs(clone_dir) if patterns.keeps(entry[2])]
        if len(kept) <= BLOBLESS_PATH_LIMIT:
            return grep_clone(clone_dir, patterns, is_blobless=True, kept=kept)
        # Too many matching files for lazy per-blob fetching; re-clone shallow so sha, files, and counts agree.
        rmtree_force(clone_dir)
        suffix = "__full" if clone_dir.exists() else ""
        clone_dir = clone(repo, folder, blobless=False, suffix=suffix)
        return grep_clone(clone_dir, patterns, is_blobless=False)
    clone_dir = clone(repo, folder, blobless=False)
    return grep_clone(clone_dir, patterns, is_blobless=False)


def search_clone(repos: list[str], patterns: Patterns, folder: Path) -> tuple[dict[str, Search], dict[str, str]]:
    def one(repo: str) -> tuple[str, Optional[Search], Optional[str]]:
        try:
            return repo, search_clone_repo(repo, patterns, folder), None
        except SourceError as error:
            return repo, None, str(error)

    ok: dict[str, Search] = {}
    failed: dict[str, str] = {}
    with ThreadPoolExecutor(max_workers=max(1, len(repos))) as pool:
        for repo, result, error in pool.map(one, repos):
            if result is not None:
                ok[repo] = result
            else:
                failed[repo] = error or "unknown error"
    return ok, failed


SEARCHES = {"sourcegraph": search_sourcegraph, "clone": search_clone}


def search_all(
    repos: list[str], patterns: Patterns, folder: Path, skip: set[str]
) -> tuple[list[str], dict[str, Search], dict[str, str], list[str]]:
    """Search with each source in order, retrying only repos that failed."""
    results: dict[str, Search] = {}
    remaining = list(repos)
    used_sources: list[str] = []
    misses: list[str] = []
    repo_errors: dict[str, list[str]] = {}
    for source in SEARCH_SOURCES:
        if source in skip or not remaining:
            continue
        try:
            ok, failed = SEARCHES[source](remaining, patterns, folder)
        except SourceError as error:
            misses.append(f"{source}: {error}")
            for repo in remaining:
                repo_errors.setdefault(repo, []).append(f"{source}: {error}")
            continue
        if ok:
            used_sources.append(source)
            results.update(ok)
        if failed:
            for repo, msg in failed.items():
                misses.append(f"{source} ({repo}): {msg}")
                repo_errors.setdefault(repo, []).append(f"{source}: {msg}")
        remaining = [repo for repo in remaining if repo not in results]
    if not results:
        raise SourceError("every search source failed: " + "; ".join(misses or ["no search source enabled"]))
    remaining_errors = {repo: "; ".join(repo_errors.get(repo, ["not searched"])) for repo in remaining}
    return used_sources, results, remaining_errors, misses


def show(spec: str, skip: set[str]) -> str:
    repo, _, rest = spec.partition("@")
    sha, _, path = rest.partition(":")
    quoted_sha = urllib.parse.quote(sha, safe="")
    quoted_path = urllib.parse.quote(path.lstrip("/"), safe="/")
    misses = []
    for source, url in SHOW_URLS.items():
        if source in skip:
            continue
        try:
            body = fetch(url.format(repo=repo, sha=quoted_sha, path=quoted_path))
        except SourceError as error:
            misses.append(str(error))
            continue
        if body is not None:
            return body.decode("utf-8", errors="replace")
        misses.append(f"{source}: not found")
    raise SourceError(f"{spec}: " + "; ".join(misses))


def last_touched(spec: str) -> str:
    """Name the newest commit at or before sha that touched path, from its commit feed."""
    repo, _, rest = spec.partition("@")
    sha, _, path = rest.partition(":")
    quoted_sha = urllib.parse.quote(sha, safe="")
    quoted_path = urllib.parse.quote(path.lstrip("/"), safe="/")
    try:
        body = fetch(f"https://github.com/{repo}/commits/{quoted_sha}/{quoted_path}.atom")
    except SourceError:
        return "unknown"
    feed = (body or b"").decode("utf-8", errors="replace")
    commit = re.search(r"Commit/([0-9a-f]{40})", feed)
    updated = re.search(r"<entry>.*?<updated>([^<]+)</updated>", feed, re.S)
    return f"{commit.group(1)[:12]} {updated.group(1)[:10]}" if commit and updated else "unknown"


def survey(options: argparse.Namespace, patterns: Patterns, skip: set[str], folder: Path) -> int:
    top_files = options.top if options.top is not None else DEFAULT_FILES_TOP
    top_counts = options.top if options.top is not None else DEFAULT_MATCH_TOP

    gate_sources = [source for source in GATE_SOURCES if source not in skip]
    with ThreadPoolExecutor(max_workers=len(options.repos)) as pool:
        gated = dict(zip(options.repos, pool.map(lambda repo: gate_repo(repo, gate_sources), options.repos)))

    window = timedelta(days=options.window_days)
    verdicts: dict[str, tuple[bool, str]] = {}
    for repo, (gate, misses) in gated.items():
        if gate is None:
            verdicts[repo] = (False, "no gate source knows it: " + "; ".join(misses))
        else:
            verdicts[repo] = verdict(repo, gate, options.min_stars, window)
    passing = [repo for repo, (passed, _) in verdicts.items() if passed]

    used_sources: list[str] = []
    searches: dict[str, Search] = {}
    search_errors: dict[str, str] = {}
    if passing:
        used_sources, searches, search_errors, misses = search_all(passing, patterns, folder, skip)
        print(f"search via {', '.join(used_sources)}" + (f" (after: {'; '.join(misses)})" if misses else ""))

    any_failed = False
    for repo in options.repos:
        passed, summary = verdicts[repo]
        if not passed:
            print(f"\n## {repo}: excluded ({summary})")
            continue
        if repo not in searches:
            any_failed = True
            print(f"\n## {repo}: passes gate ({summary})")
            print(f"search failed: {search_errors.get(repo, 'unknown error')}")
            continue
        search = searches[repo]
        print(f"\n## {repo}: passes gate ({summary})")
        print(f"head: {search.sha[:12]}  link: https://github.com/{repo}/tree/{search.sha}/")
        if search.files is not None:
            shown = search.files[:top_files]
            suffix = f" (showing {len(shown)})" if len(shown) < len(search.files) else ""
            print(f"- files: {len(search.files)} matching{suffix}")
            for path in shown:
                print(f"    {path}")
        for label, files in search.counts.items():
            print(f"- {label}: {sum(files.values())} lines in {len(files)} files")
            for path, hits in sorted(files.items(), key=lambda item: -item[1])[:top_counts]:
                print(f"    {hits:>5}  {path}")
    return 1 if any_failed else 0


def show_all(specs: list[str], skip: set[str]) -> int:
    """Print every requested file, fetching all files and their last commits at once."""

    def one(spec: str) -> tuple[str, bool]:
        try:
            return f"===== {spec} (last touched: {last_touched(spec)})\n{show(spec, skip)}", False
        except SourceError as error:
            return f"===== {spec}\nerror: {error}", True

    with ThreadPoolExecutor(max_workers=len(specs)) as pool:
        outputs = list(pool.map(one, specs))
    print("\n".join(text for text, _ in outputs))
    return 1 if any(failed for _, failed in outputs) else 0


def compile_optional_regex(
    parser: argparse.ArgumentParser, flag: str, value: str, flags: int
) -> Optional[re.Pattern[str]]:
    if not value:
        return None
    try:
        return re.compile(value, flags)
    except re.error as error:
        parser.error(f"invalid {flag} regex {value!r}: {error}")


def validate_inputs(parser: argparse.ArgumentParser, options: argparse.Namespace) -> Optional[Patterns]:
    unknown_skip = sorted(set(options.skip) - VALID_SKIP)
    if unknown_skip:
        parser.error(f"unknown --skip source(s): {', '.join(unknown_skip)} (valid: {', '.join(sorted(VALID_SKIP))})")
    if options.top is not None and options.top < 0:
        parser.error("--top must be >= 0")
    if options.min_stars < 0:
        parser.error("--min-stars must be >= 0")
    if options.window_days < 0:
        parser.error("--window-days must be >= 0")

    if options.show:
        if (
            options.repos
            or options.files
            or options.pattern
            or options.path
            or options.exclude
            or options.ignore_case
            or options.top is not None
        ):
            parser.error("--show cannot be combined with survey flags or repo arguments")
        cleaned_specs: list[str] = []
        for spec in options.show:
            repo, at, rest = spec.partition("@")
            sha, colon, path = rest.partition(":")
            clean_path = path.lstrip("/")
            if (
                not at
                or not colon
                or not valid_repo(repo)
                or not valid_sha(sha)
                or not clean_path
                or ".." in clean_path.split("/")
            ):
                parser.error(f"invalid --show spec {spec!r}; expected owner/name@sha:path")
            cleaned_specs.append(f"{repo}@{sha}:{clean_path}")
        options.show = cleaned_specs
        return None

    if not options.repos or (not options.files and not options.pattern):
        parser.error("give at least one repo and --files or one --pattern")
    deduped_repos: list[str] = []
    seen_repos: set[str] = set()
    for repo in options.repos:
        if not valid_repo(repo):
            parser.error(f"invalid repo {repo!r}; expected owner/name")
        key = repo.lower()
        if key not in seen_repos:
            seen_repos.add(key)
            deduped_repos.append(repo)
    options.repos = deduped_repos

    flags = re.IGNORECASE if options.ignore_case else 0
    path_re = compile_optional_regex(parser, "--path", options.path, flags)
    exclude_re = compile_optional_regex(parser, "--exclude", options.exclude, flags)

    items: list[tuple[str, str]] = []
    seen_labels: set[str] = set()
    for entry in options.pattern:
        label, sep, regex = entry.partition("=")
        if not sep or not label or not regex:
            parser.error(f"invalid --pattern {entry!r}; expected label=regex")
        if label in seen_labels:
            parser.error(f"duplicate --pattern label {label!r}")
        try:
            re.compile(regex, flags)
        except re.error as error:
            parser.error(f"invalid --pattern regex for {label!r}: {error}")
        seen_labels.add(label)
        items.append((label, regex))

    return Patterns(items, options.files, options.path, options.exclude, options.ignore_case, path_re, exclude_re)


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("repos", nargs="*", help="owner/name of each candidate")
    parser.add_argument("--files", action="store_true", help="list matching file paths without downloading file contents")
    parser.add_argument("-p", "--pattern", action="append", default=[], help="label=regex, valid in RE2 and PCRE")
    parser.add_argument("--path", default="", help="regex a searched path must match, such as '\\.py$'")
    parser.add_argument("--exclude", default="", help="regex a searched path must not match, such as 'test'")
    parser.add_argument("--ignore-case", action="store_true")
    parser.add_argument("--top", type=int, default=None, help="entries listed per repo (default: 20 for --files, 5 for patterns)")
    parser.add_argument("--min-stars", type=int, default=1000)
    parser.add_argument("--window-days", type=int, default=90)
    parser.add_argument("--skip", action="append", default=[], help="source to leave out; repeatable")
    parser.add_argument("--show", action="append", default=[], help="owner/repo@sha:path to print; repeatable")
    options = parser.parse_args()
    patterns = validate_inputs(parser, options)
    skip = set(options.skip)
    try:
        if options.show:
            return show_all(options.show, skip)
        assert patterns is not None
        folder = Path(tempfile.mkdtemp(prefix="ask-top-repos-"))
        try:
            return survey(options, patterns, skip, folder)
        finally:
            try:
                rmtree_force(folder)
            except OSError:
                pass
    except SourceError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
