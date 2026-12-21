"""Watch local de dossiers sources, sans listener réseau."""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import tempfile
import time


_EXTENSIONS = (".c", ".rs", ".rust", ".ll", ".wat")
_SKIPPED_DIRS = {".git", ".build", "__pycache__", "node_modules", "target"}


def snapshot(root):
    result = {}
    for directory, dirs, files in os.walk(root):
        dirs[:] = [name for name in dirs if name not in _SKIPPED_DIRS]
        for name in files:
            lower = name.lower()
            if not lower.endswith(_EXTENSIONS) or lower.endswith(".aegis.ll"):
                continue
            path = os.path.join(directory, name)
            try:
                stat = os.stat(path)
            except OSError:
                continue
            result[path] = (stat.st_mtime_ns, stat.st_size)
    return result


def changed(before, after):
    paths = {path for path in after if before.get(path) != after[path]}
    paths.update(path for path in before if path not in after)
    return sorted(paths)


def _scan(path, hot_only=False):
    try:
        from .cli import main
    except ImportError:
        from cli import main
    args = ["--scan-file", path, "--no-cache"]
    if hot_only:
        args.append("--hot-only")
    return main(args)


def _scan_text(text, suffix, hot_only=False):
    fd, temporary = tempfile.mkstemp(prefix="aegis_watch_", suffix=suffix)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(text)
        return _scan(temporary, hot_only)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def _process_c(path, hot_only):
    clang = shutil.which("clang")
    if clang is None:
        print(f"{path}: CLANG_UNAVAILABLE")
        return 2
    try:
        completed = subprocess.run(
            [clang, "-O1", "-S", "-emit-llvm", "-o", "-", path],
            capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError) as exc:
        print(f"{path}: CLANG_ERROR {exc}")
        return 2
    if completed.returncode != 0:
        print(f"{path}: CLANG_ERROR {(completed.stderr or '')[:300]}")
        return 2
    return _scan_text(completed.stdout, ".ll", hot_only)


def _process_rust(path, hot_only):
    rustc = shutil.which("rustc")
    if rustc is None:
        print(f"{path}: RUSTC_UNAVAILABLE")
        return 2
    fd, temporary = tempfile.mkstemp(prefix="aegis_watch_", suffix=".ll")
    os.close(fd)
    os.unlink(temporary)
    try:
        completed = subprocess.run(
            [rustc, f"--emit=llvm-ir={temporary}", "-O", "--crate-type=lib", path],
            capture_output=True, text=True, timeout=30)
        if completed.returncode != 0:
            print(f"{path}: RUSTC_ERROR {(completed.stderr or '')[:300]}")
            return 2
        return _scan(temporary, hot_only)
    except (OSError, subprocess.SubprocessError) as exc:
        print(f"{path}: RUSTC_ERROR {exc}")
        return 2
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def process_path(path, hot_only=False):
    lower = path.lower()
    if lower.endswith((".ll", ".wat")):
        return _scan(path, hot_only)
    if lower.endswith((".rs", ".rust")):
        return _process_rust(path, hot_only)
    if lower.endswith(".c"):
        return _process_c(path, hot_only)
    print(f"{path}: SOURCE_TYPE_UNSUPPORTED")
    return 2


def _invoke(callback, path, hot_only):
    try:
        return callback(path, hot_only)
    except Exception as exc:
        print(f"{path}: WATCH_ERROR {type(exc).__name__}: {exc}")
        return 2


def watch(root, interval=1.0, once=False, hot_only=False, callback=None):
    root = os.path.abspath(root)
    if not os.path.isdir(root):
        raise ValueError(f"répertoire introuvable : {root}")
    callback = callback or process_path
    before = snapshot(root)
    initial = sorted(before)
    if once:
        return [_invoke(callback, path, hot_only) for path in initial]
    for path in initial:
        _invoke(callback, path, hot_only)
    while True:
        time.sleep(max(0.05, interval))
        after = snapshot(root)
        for path in changed(before, after):
            if os.path.isfile(path):
                _invoke(callback, path, hot_only)
        before = after


def main(argv=None):
    parser = argparse.ArgumentParser(prog="aegis-watch")
    parser.add_argument("directory")
    parser.add_argument("--interval", type=float, default=1.0)
    parser.add_argument("--once", action="store_true")
    parser.add_argument("--hot-only", action="store_true")
    args = parser.parse_args(argv)
    try:
        result = watch(args.directory, args.interval, args.once, args.hot_only)
    except KeyboardInterrupt:
        return 0
    except (OSError, ValueError) as exc:
        print(f"aegis-watch: {exc}")
        return 2
    return 0 if result is None or all(code == 0 for code in result) else 2


if __name__ == "__main__":
    raise SystemExit(main())
