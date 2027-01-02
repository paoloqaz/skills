#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.9"
# ///
"""Gate, search, and read a batch of GitHub repos in one call.

Needs only Python's standard library and git, and calls no rate-limited API.
Gate tries its sources in order and moves to the next when one fails or
returns data that fails validation.

  gate:   ecosystems (repos.ecosyste.ms), page (the github.com repo page and
          commit feed)
  search: bare shallow/blobless git clone with git ls-tree and git grep (or
          Python re when git lacks PCRE)
  show:   raw.githubusercontent.com, with the last commit that touched the
          file from its commit feed

Patterns must be valid in both PCRE2 and Python re (avoid Python-only
(?a)/(?u) and PCRE-only \\p{...}/(?<name>...)), such as '\\bmedia_?type\\b'.
Searching may clone into a temp folder, which the script deletes before it exits;
read the files you need with --show.

    survey.py owner/repo ... --files [--path '\\.md$'] [--exclude 'test'] [--top 20]
    survey.py owner/repo ... -p media='\\bmedia_?type\\b' -p mime='\\bmime_?type\\b' \\
        [--path '\\.py$'] [--exclude 'test'] [--ignore-case] [--top 5] [--skip SOURCE]
    survey.py --show owner/repo@sha:path [--show ...]
"""

from __future__ import annotations

import argparse
import http.client
import json
import os
import random
import re
import shutil
import ssl
import stat
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, NamedTuple, Optional

GATE_SOURCES = ("ecosystems", "page")
VALID_SKIP = frozenset(GATE_SOURCES)
RAW_GITHUB_URL = "https://raw.githubusercontent.com/{repo}/{sha}/{path}"
CLONE_URL = "https://github.com/{repo}.git"

TIMEOUT_SECONDS = 60
LAST_TOUCHED_TIMEOUT = 15
CLONE_TIMEOUT_SECONDS = 180
ECOSYSTEMS_MAX_STALENESS = timedelta(days=14)
BLOBLESS_PATH_LIMIT = 200
CAT_FILE_BATCH_SIZE = 200
MAX_PYTHON_BLOB_BYTES = 10 * 1024 * 1024
DEFAULT_FILES_TOP = 20
DEFAULT_MATCH_TOP = 5
MAX_WORKERS = 8
MAX_PATTERN_WORKERS = 4
FETCH_ATTEMPTS = 3
RETRYABLE_HTTP_CODES = frozenset((429, 500, 502, 503, 504))

GIT_STRIP_ENV = (
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_INDEX_FILE",
    "GIT_COMMON_DIR",
    "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
)


def _build_git_env(base: dict[str, str]) -> dict[str, str]:
    env = {k: v for k, v in base.items() if k not in GIT_STRIP_ENV}
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GCM_INTERACTIVE"] = "never"
    return env


GIT_ENV = _build_git_env(dict(os.environ))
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


_TLS_LOCK = threading.Lock()
_TLS_CONTEXT: Optional[ssl.SSLContext] = None
_PCRE_LOCK = threading.Lock()
_PCRE_SUPPORTED: Optional[bool] = None


def get_tls_context() -> ssl.SSLContext:
    """Create the SSL context on first network call so --help and validation stay fast."""
    global _TLS_CONTEXT
    with _TLS_LOCK:
        if _TLS_CONTEXT is None:
            _TLS_CONTEXT = tls_context()
        return _TLS_CONTEXT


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
        if func in (os.unlink, os.rmdir, os.remove):
            parent = os.path.dirname(path)
            if parent:
                try:
                    os.chmod(parent, os.stat(parent).st_mode | stat.S_IRWXU)
                except OSError:
                    pass
        try:
            mode = os.lstat(path).st_mode
            if not stat.S_ISLNK(mode):
                add_bits = stat.S_IRWXU if stat.S_ISDIR(mode) else (stat.S_IWRITE | stat.S_IREAD)
                os.chmod(path, mode | add_bits)
        except OSError:
            pass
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


def _retry_delay(attempt: int, retry_after: Optional[str] = None) -> float:
    if retry_after is not None:
        try:
            return min(5.0, max(0.0, float(retry_after.strip())))
        except ValueError:
            pass
    return 0.5 * (2 ** attempt) + random.uniform(0.0, 0.25)


def fetch(url: str, timeout: float = TIMEOUT_SECONDS) -> Optional[bytes]:
    """GET a URL; None on 404, retrying transient failures before raising SourceError."""
    request = urllib.request.Request(url, headers={"User-Agent": "ask-top-repos"})
    for attempt in range(FETCH_ATTEMPTS):
        try:
            with urllib.request.urlopen(request, timeout=timeout, context=get_tls_context()) as response:
                return response.read()
        except urllib.error.HTTPError as error:
            try:
                code = error.code
                header = error.headers.get("Retry-After") if error.headers else None
            finally:
                error.close()
            if code == 404:
                return None
            if code in RETRYABLE_HTTP_CODES and attempt + 1 < FETCH_ATTEMPTS:
                time.sleep(_retry_delay(attempt, header))
                continue
            raise SourceError(f"HTTP {code} from {url}") from error
        except (OSError, http.client.HTTPException) as error:
            reason = getattr(error, "reason", None)
            if isinstance(error, ssl.SSLCertVerificationError) or isinstance(reason, ssl.SSLCertVerificationError):
                raise SourceError(f"{error} from {url}") from error
            if attempt + 1 < FETCH_ATTEMPTS:
                time.sleep(_retry_delay(attempt))
                continue
            raise SourceError(f"{error} from {url}") from error
    raise AssertionError("unreachable")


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
    return git_bytes(args, timeout=timeout, no_match_ok=no_match_ok).decode("utf-8", errors="replace")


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
                    ["git", "grep", "--no-index", "-P", "-q", "-e", "a", "--", script.name],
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


def gate_page(repo: str, min_stars: int = 0) -> Optional[Gate]:
    body = fetch(f"https://github.com/{repo}")
    if body is None:
        return None
    page = body.decode("utf-8", errors="replace")
    # the page embeds its repository data as JSON
    stars_match = re.search(r'"stargazerCount":(\d+)', page)
    archived_match = re.search(r'"isArchived":(true|false)', page)
    if not stars_match or not archived_match:
        raise SourceError("page: no stargazerCount or isArchived")
    stars = int(stars_match.group(1))
    archived = archived_match.group(1) == "true"
    if archived or stars < min_stars:
        return Gate("page", stars, archived, None)
    activity = feed_updated(f"https://github.com/{repo}/commits.atom")
    return Gate("page", stars, archived, activity)


GATES = {"ecosystems": gate_ecosystems, "page": gate_page}


def gate_repo(repo: str, sources: list[str], min_stars: int = 0) -> tuple[Optional[Gate], list[str], bool]:
    """Return (gate, misses, had_error) from the first working gate source."""
    misses = []
    had_error = False
    for source in sources:
        try:
            gate = GATES[source](repo, min_stars) if source == "page" else GATES[source](repo)
        except SourceError as error:
            had_error = True
            misses.append(str(error))
            continue
        if gate is not None:
            return gate, misses, had_error
        misses.append(f"{source}: not found")
    return None, misses, had_error


def verdict(repo: str, gate: Gate, min_stars: int, window: timedelta) -> tuple[bool, str]:
    summary = f"via {gate.source}, stars={gate.stars}, activity={gate.activity.date() if gate.activity else 'unknown'}"
    if gate.archived:
        return False, f"archived; {summary}"
    if gate.stars < min_stars:
        return False, f"under {min_stars} stars, downloads unchecked; {summary}"
    cutoff = datetime.now(timezone.utc) - window
    if gate.activity is None or gate.activity < cutoff:
        release: Optional[datetime] = None
        release_label = "none"
        try:
            release = feed_updated(f"https://github.com/{repo}/releases.atom")
            if release is not None:
                release_label = str(release.date())
        except SourceError:
            release_label = "unverified"
        if release is None or release < cutoff:
            return (
                False,
                f"no commit or release in {window.days} days; {summary}, release={release_label}",
            )
        summary += f", release={release.date()}"
    return True, summary


# Search: shallow or blobless git clone, returning (ok, failed).


def clone(repo: str, folder: Path, blobless: bool = False, suffix: str = "") -> Path:
    target = folder / (repo.lower().replace("/", "@") + suffix + ".git")
    if not target.exists():
        args = ["clone", "--quiet", "--bare", "--depth", "1", "--no-tags", "-c", "gc.auto=0"]
        if blobless:
            args.append("--filter=blob:none")
        args.extend([CLONE_URL.format(repo=repo), str(target)])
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


def _cmdline_len(args: list[str]) -> int:
    return len(subprocess.list2cmdline(args).encode("utf-16-le")) // 2


def chunk_paths(paths: list[str], base_len: int = 0, max_chars: int = 24_000) -> list[list[str]]:
    """Split pathspec args into chunks safe for Windows CreateProcess command-line limits."""
    budget = max_chars - base_len
    if budget < 1_000:
        raise SourceError(f"git command line exceeds safe Windows budget ({base_len} chars before paths)")
    chunks: list[list[str]] = []
    current: list[str] = []
    length = 0
    for path in paths:
        cost = _cmdline_len([path]) + 1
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
    if not patterns.items:
        return {}
    prefix = b"HEAD:"
    parallel = len(patterns.items) > 1

    def grep_one(item: tuple[str, str]) -> tuple[str, dict[str, int]]:
        label, regex = item
        base = [
            "--literal-pathspecs",
            "-c",
            "core.quotepath=false",
            "-c",
            "color.ui=never",
            "-c",
            "color.grep=never",
        ]
        if parallel:
            base.extend(["-c", "grep.threads=1"])
        base.extend([
            "-C",
            str(clone_dir),
            "grep",
            "--no-color",
            "-I",
            "-c",
            "-z",
            "-P",
        ])
        if patterns.ignore_case:
            base.append("-i")
        base.extend(["-e", regex, "HEAD"])
        base_len = _cmdline_len(["git", *base]) + 4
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
                    try:
                        files[path] = int(hits_bytes)
                    except ValueError as error:
                        raise SourceError(f"git grep: unexpected count {hits_bytes!r}") from error
        return label, files

    # Run pattern #0 first so blobless promisor fetches complete before concurrent greps start.
    first = grep_one(patterns.items[0])
    rest = patterns.items[1:]
    if rest:
        with ThreadPoolExecutor(max_workers=min(len(rest), MAX_PATTERN_WORKERS)) as pool:
            rest_results = list(pool.map(grep_one, rest))
    else:
        rest_results = []
    return dict([first, *rest_results])


def grep_with_python(
    clone_dir: Path, patterns: Patterns, blobs: list[tuple[str, str, str]], is_blobless: bool
) -> dict[str, dict[str, int]]:
    """Portable fallback for git builds without PCRE (-P)."""
    regular = [(oid, path) for mode, oid, path in blobs if mode != "120000"]
    if is_blobless and regular:
        # Prefetch target blobs in one batch per path chunk rather than one round-trip per object.
        base = ["--literal-pathspecs", "-C", str(clone_dir), "grep", "-I", "-l", "-F", "-e", "", "HEAD", "--"]
        base_len = _cmdline_len(["git", *base]) + 4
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
    if patterns.path_re:
        clone_dir = clone(repo, folder, blobless=True)
        kept = [entry for entry in list_blobs(clone_dir) if patterns.keeps(entry[2])]
        if len(kept) <= BLOBLESS_PATH_LIMIT:
            return grep_clone(clone_dir, patterns, is_blobless=True, kept=kept)
        # Too many matching files for lazy per-blob fetching; re-clone shallow so sha, files, and counts agree.
        rmtree_force(clone_dir)
        suffix = "@full" if clone_dir.exists() else ""
        clone_dir = clone(repo, folder, blobless=False, suffix=suffix)
        return grep_clone(clone_dir, patterns, is_blobless=False)
    clone_dir = clone(repo, folder, blobless=False)
    return grep_clone(clone_dir, patterns, is_blobless=False)


def survey_repo(
    repo: str,
    gate_sources: list[str],
    min_stars: int,
    window: timedelta,
    patterns: Patterns,
    folder: Path,
) -> tuple[str, str, Optional[Search], Optional[str]]:
    """Gate and, if passing, search one repository in a single worker."""
    gate, misses, had_error = gate_repo(repo, gate_sources, min_stars)
    if gate is None:
        if had_error:
            return "gate_failed", "; ".join(misses), None, None
        return "excluded", "no gate source knows it: " + "; ".join(misses), None, None
    passed, summary = verdict(repo, gate, min_stars, window)
    if not passed:
        return "excluded", summary, None, None
    try:
        return "passed", summary, search_clone_repo(repo, patterns, folder), None
    except SourceError as error:
        return "search_failed", summary, None, str(error)


def show(spec: str) -> str:
    repo, _, rest = spec.partition("@")
    sha, _, path = rest.partition(":")
    quoted_sha = urllib.parse.quote(sha, safe="")
    quoted_path = urllib.parse.quote(path.lstrip("/"), safe="/")
    body = fetch(RAW_GITHUB_URL.format(repo=repo, sha=quoted_sha, path=quoted_path))
    if body is None:
        raise SourceError(f"{spec}: not found")
    return body.decode("utf-8", errors="replace")


def last_touched(spec: str) -> str:
    """Name the newest commit at or before sha that touched path, from its commit feed."""
    repo, _, rest = spec.partition("@")
    sha, _, path = rest.partition(":")
    quoted_sha = urllib.parse.quote(sha, safe="")
    quoted_path = urllib.parse.quote(path.lstrip("/"), safe="/")
    try:
        body = fetch(
            f"https://github.com/{repo}/commits/{quoted_sha}/{quoted_path}.atom",
            timeout=LAST_TOUCHED_TIMEOUT,
        )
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
    window = timedelta(days=options.window_days)
    with ThreadPoolExecutor(max_workers=min(len(options.repos), MAX_WORKERS)) as pool:
        outcomes = list(
            pool.map(
                lambda repo: survey_repo(repo, gate_sources, options.min_stars, window, patterns, folder),
                options.repos,
            )
        )

    any_failed = False
    for repo, (status, summary, search, error) in zip(options.repos, outcomes):
        if status == "excluded":
            print(f"\n## {repo}: excluded ({summary})")
            continue
        if status == "gate_failed":
            any_failed = True
            print(f"\n## {repo}: gate failed ({summary})")
            continue
        if status == "search_failed" or search is None:
            any_failed = True
            print(f"\n## {repo}: passes gate ({summary})")
            print(f"search failed: {error or 'unknown error'}")
            continue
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


def show_all(specs: list[str]) -> int:
    """Print every requested file, fetching contents and last commits concurrently."""
    with ThreadPoolExecutor(max_workers=min(len(specs) * 2, MAX_WORKERS * 2)) as pool:
        pending = [(spec, pool.submit(show, spec), pool.submit(last_touched, spec)) for spec in specs]
        outputs: list[tuple[str, bool]] = []
        for spec, content_fut, touched_fut in pending:
            try:
                content = content_fut.result()
            except SourceError as error:
                touched_fut.cancel()
                outputs.append((f"===== {spec}\nerror: {error}", True))
                continue
            touched = touched_fut.result()
            outputs.append((f"===== {spec} (last touched: {touched})\n{content}", False))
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

    if options.show:
        if (
            options.repos
            or options.files
            or options.pattern
            or options.path
            or options.exclude
            or options.ignore_case
            or options.top is not None
            or options.min_stars is not None
            or options.window_days is not None
            or options.skip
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

    if options.min_stars is None:
        options.min_stars = 1000
    if options.window_days is None:
        options.window_days = 90
    if options.min_stars < 0:
        parser.error("--min-stars must be >= 0")
    if options.window_days < 0:
        parser.error("--window-days must be >= 0")
    if set(options.skip) >= set(GATE_SOURCES):
        parser.error("cannot skip every gate source")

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

    return Patterns(items, options.files, options.ignore_case, path_re, exclude_re)


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("repos", nargs="*", help="owner/name of each candidate")
    parser.add_argument("--files", action="store_true", help="list matching file paths without downloading file contents")
    parser.add_argument(
        "-p",
        "--pattern",
        action="append",
        default=[],
        help="label=regex, valid in both PCRE2 and Python re",
    )
    parser.add_argument("--path", default="", help="regex a searched path must match, such as '\\.py$'")
    parser.add_argument("--exclude", default="", help="regex a searched path must not match, such as 'test'")
    parser.add_argument("--ignore-case", action="store_true")
    parser.add_argument("--top", type=int, default=None, help="entries listed per repo (default: 20 for --files, 5 for patterns)")
    parser.add_argument("--min-stars", type=int, default=None, help="minimum GitHub stars (default: 1000)")
    parser.add_argument("--window-days", type=int, default=None, help="max days since last commit or release (default: 90)")
    parser.add_argument("--skip", action="append", default=[], help="gate source to leave out (ecosystems, page); repeatable")
    parser.add_argument("--show", action="append", default=[], help="owner/repo@sha:path to print; repeatable")
    options = parser.parse_args()
    patterns = validate_inputs(parser, options)
    skip = set(options.skip)
    try:
        if options.show:
            return show_all(options.show)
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
