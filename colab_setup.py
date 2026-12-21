#!/usr/bin/env python3
"""Lanceur tout-en-un Aegis-bv pour Google Colab (ou machine nue).

    python colab_setup.py            → démo certifiée (4 fonctions inédites)
    python colab_setup.py --menu     → interface interactive (6 modes)
    python colab_setup.py --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
"""

import os
import shutil
import subprocess
import sys
import time
import shlex

_HERE = os.path.dirname(os.path.abspath(__file__))
for _p in (_HERE, os.path.join(_HERE, "aegis_bv")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
from i18n import select_language_interactive, tr  # noqa: E402

HOME = os.path.expanduser("~")
LEAN_VERSION = "leanprover/lean4:v4.28.0"
ELAN_URL = "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
RUSTUP_URL = "https://sh.rustup.rs"

DEMOS = [
    ("mul73", ["--spec", "mul:0,4", "--consts", "0,1,3,73", "--max-cost", "4", "--smt-instrs", "4"]),
    ("mul45", ["--spec", "mul:0,6", "--consts", "0,1,2,3,5,45", "--max-cost", "4", "--smt-instrs", "4"]),
    ("isolate", ["--expr", "(x ^ (x & (x - 1)))", "--arity", "1", "--max-cost", "3", "--smt-instrs", "3"]),
    ("udiv3", ["--spec", "udiv:0,3", "--consts", "0,1,3", "--max-cost", "10"]),
]


def sh(cmd, timeout=1800):
    return subprocess.run(cmd, shell=True, executable="/bin/bash", capture_output=True,
                          text=True, timeout=timeout, check=True, env=os.environ.copy())


def _lean_version_ok():
    if shutil.which("lean") is None:
        return False
    try:
        r = subprocess.run(["lean", "--version"], capture_output=True, text=True, timeout=120, check=True)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError):
        return False
    return "4.28.0" in (r.stdout + r.stderr)


def _rustc_version_ok():
    if shutil.which("rustc") is None:
        return False
    try:
        r = subprocess.run(["rustc", "--version"], capture_output=True, text=True, timeout=120, check=True)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError):
        return False
    return r.stdout.strip().startswith("rustc")


def _lean_version_str():
    try:
        return subprocess.run(["lean", "--version"], capture_output=True, text=True, timeout=60).stdout.strip() or "?"
    except OSError:
        return "?"


def _rustc_version_str():
    try:
        return subprocess.run(["rustc", "--version"], capture_output=True, text=True, timeout=60).stdout.strip() or "?"
    except OSError:
        return "?"

def _persist_tool_path():
    paths = (os.path.join(HOME, ".elan", "bin"),
             os.path.join(HOME, ".cargo", "bin"))
    os.environ["PATH"] = os.pathsep.join(paths) + os.pathsep + os.environ.get("PATH", "")
    block = ("# Aegis-bv toolchain PATH\n"
             f"export PATH={shlex.quote(os.pathsep.join(paths))}:\"$PATH\"\n")
    for profile in (".bashrc", ".profile"):
        path = os.path.join(HOME, profile)
        try:
            with open(path, "r", encoding="utf-8") as handle:
                content = handle.read()
        except FileNotFoundError:
            content = ""
        start = content.find("# Aegis-bv toolchain PATH")
        if start >= 0:
            end = content.find("\n", content.find("\n", start) + 1)
            content = content[:start] + content[end + 1:] if end >= 0 else content[:start]
        content = content.rstrip("\n")
        with open(path, "w", encoding="utf-8") as handle:
            handle.write((content + "\n\n" if content else "") + block)


def install_all():
    _persist_tool_path()
    t_all = time.time()
    print("═" * 70)
    print(tr("colab.banner"))
    print("═" * 70)
    steps = []
    if _lean_version_ok():
        print(tr("colab.lean_present")); steps.append(("Lean 4.28.0", 0.0))
    else:
        print(tr("colab.lean_install")); t0 = time.time()
        sh('set -euo pipefail; curl -fsSL ' + ELAN_URL + ' | sh -s -- -y --default-toolchain ' + LEAN_VERSION)
        if not _lean_version_ok():
            raise RuntimeError(tr("colab.lean_failed"))
        steps.append(("Lean 4.28.0", time.time() - t0))
        print(f"    ✓ {_lean_version_str()}  ({time.time() - t0:.0f}s)")
    if _rustc_version_ok():
        print(tr("colab.rustc_present")); steps.append(("rustc", 0.0))
    else:
        print(tr("colab.rustc_install")); t0 = time.time()
        sh('set -euo pipefail; curl -fsSL ' + RUSTUP_URL + ' | sh -s -- -y --profile minimal')
        if not _rustc_version_ok():
            raise RuntimeError(tr("colab.rustc_failed"))
        steps.append(("rustc", time.time() - t0))
        print(f"    ✓ {_rustc_version_str()}  ({time.time() - t0:.0f}s)")
    try:
        import bitwuzla  # noqa: F401
        print(tr("colab.bitwuzla_present")); steps.append(("Bitwuzla", 0.0))
    except ImportError:
        print(tr("colab.bitwuzla_install")); t0 = time.time()
        # PEP 668 (Ubuntu 24.04+, Debian 12+) : l'environnement géré par le
        # système refuse pip sans `--break-system-packages` — on tente
        # l'installation normale puis le repli, sans masquer un vrai échec.
        r = subprocess.run([sys.executable, "-m", "pip", "install",
                            "bitwuzla==0.11.1", "-q"],
                           timeout=600)
        if r.returncode != 0:
            subprocess.run([sys.executable, "-m", "pip", "install",
                            "bitwuzla==0.11.1", "-q",
                            "--break-system-packages"],
                           check=True, timeout=600)
        import bitwuzla  # noqa: F401
        steps.append(("Bitwuzla", time.time() - t0))
        print(f"    ✓ bitwuzla 0.11.1  ({time.time() - t0:.0f}s)")
    print("─" * 70)
    for name, dt in steps:
        detail = tr("colab.step_present") if dt == 0.0 else tr("colab.step_installed", dt=f"{dt:.0f}s")
        print(f"  ✓ {name:<12} {detail}")
    print(tr("colab.env_ready", s=f"{time.time() - t_all:.0f}s",
             lean=_lean_version_str(), rustc=_rustc_version_str()))
    print("═" * 70)


def _demo_info(json_path):
    import json
    try:
        with open(json_path) as f:
            res = json.load(f)["result"]
        return (res.get("status"), res.get("cost"), res.get("stage"), res.get("lean_s"))
    except Exception:
        return (None, None, None, None)


def run_demo(name, args):
    import json
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "aegis_bv"))
    from cli import main as cli_main
    out = f"Optimized_{name}.lean"
    print(tr("colab.demo_header", name=name))
    t0 = time.time()
    code = cli_main([*args, "--name", f"aegis_{name}", "--out", out, "--json", f"{name}.json"])
    status = tr("colab.demo_failure_default")
    try:
        with open(f"{name}.json") as f:
            status = json.load(f)["result"]["status"]
    except Exception:
        pass
    if status in ("PROVED", "CACHED", "CACHED_EXHAUSTIVE") and code == 0:
        print(tr("colab.demo_proved", out=out, status=status, dt=f"{time.time() - t0:.1f}s"))
    elif status == "FAILED":
        print(tr("colab.demo_not_found"))
    else:
        print(tr("colab.demo_status", name=name, status=status, code=code,
                 dt=f"{time.time() - t0:.1f}s"))
    return code == 0 and status in ("PROVED", "CACHED", "CACHED_EXHAUSTIVE")


def _final_table(rows, total_s):
    print("═" * 70)
    print(tr("colab.recap_title"))
    print("─" * 70)
    print(tr("colab.table_header", h1=tr("colab.h_function"), h2=tr("colab.h_status"),
             h3=tr("colab.h_cost"), h4=tr("colab.h_proof"), h5=tr("colab.h_time"),
             h6=tr("colab.h_deliverable")))
    print("  " + "─" * 66)
    for name, ok, info, dt in rows:
        status, cost, stage, lean_s = info
        st = (status or "PROVED") if ok else (status if status in ("FAILED", "COST_MISMATCH") else "FAILED")
        cost_s = f"{cost}" if isinstance(cost, int) else "—"
        lean_s = f"{lean_s:.1f}s" if isinstance(lean_s, (int, float)) else "—"
        art = f"Optimized_{name}.lean" if ok else tr("colab.no_proof")
        print(f"  {name:<11} {st:<9} {cost_s:>5} {lean_s:>7} {dt:>6.1f}s  {art}")
    print("─" * 70)
    print(tr("colab.recap_total", ok=sum(1 for _, ok, _, _ in rows if ok),
             n=len(rows), s=f"{total_s:.1f}s"))
    arts = sorted(f for f in os.listdir(".") if f.startswith("Optimized_") and f.endswith(".lean"))
    if arts:
        print(tr("colab.recompilable"))
        for a in arts:
            print(tr("colab.proof_file", a=a, n=os.path.getsize(a)))
    print("═" * 70)


def main():
    t_start = time.time()
    select_language_interactive()
    if "--menu" in sys.argv:
        install_all()
        sys.argv.remove("--menu")
        sys.argv[0] = os.path.join(os.path.dirname(os.path.abspath(__file__)), "menu.py")
        import menu
        return menu.main(initialized=True)
    install_all()
    if len(sys.argv) > 1:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "aegis_bv"))
        from cli import main as cli_main
        return cli_main(sys.argv[1:])
    rows = []
    for name, args in DEMOS:
        t0 = time.time()
        try:
            ok = run_demo(name, args)
        except Exception as e:
            print(tr("colab.demo_error", name=name, etype=type(e).__name__, e=e)); ok = False
        rows.append((name, ok, _demo_info(f"{name}.json"), time.time() - t0))
    _final_table(rows, time.time() - t_start)
    return 0 if sum(1 for _, ok, _, _ in rows if ok) == len(DEMOS) else 1


if __name__ == "__main__":
    sys.exit(main())
