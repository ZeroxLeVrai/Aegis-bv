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

HOME = os.path.expanduser("~")
LEAN_VERSION = "leanprover/lean4:v4.28.0"
ELAN_URL = "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
RUSTUP_URL = "https://sh.rustup.rs"

DEMOS = [
    ("mul73", ["--spec", "mul:0,4", "--consts", "0,1,3,73", "--max-cost", "4", "--smt-instrs", "4"]),
    ("mul45", ["--spec", "mul:0,6", "--consts", "0,1,2,3,5,45", "--max-cost", "4", "--smt-instrs", "4"]),
    ("isolate", ["--expr", "(x ^ (x & (x - 1)))", "--arity", "1", "--max-cost", "3", "--smt-instrs", "3"]),
    ("avg_floor", ["--expr", "((x & y) + ((x ^ y) >> 1))", "--arity", "2", "--max-cost", "4", "--smt-instrs", "4"]),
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


def install_all():
    os.environ["PATH"] = f"{HOME}/.elan/bin:{HOME}/.cargo/bin:" + os.environ.get("PATH", "")
    t_all = time.time()
    print("═" * 70)
    print(" Aegis-bv V18 — installation de l'environnement")
    print("═" * 70)
    steps = []
    if _lean_version_ok():
        print("  ▸ Lean déjà présent"); steps.append(("Lean 4.28.0", 0.0))
    else:
        print("  ▸ Installation elan / Lean 4.28.0 (~1 min) …"); t0 = time.time()
        sh('set -euo pipefail; curl -fsSL ' + ELAN_URL + ' | sh -s -- -y --default-toolchain ' + LEAN_VERSION)
        if not _lean_version_ok():
            raise RuntimeError("installation Lean 4.28.0 échouée")
        steps.append(("Lean 4.28.0", time.time() - t0))
        print(f"    ✓ {_lean_version_str()}  ({time.time() - t0:.0f}s)")
    if _rustc_version_ok():
        print("  ▸ rustc déjà présent"); steps.append(("rustc", 0.0))
    else:
        print("  ▸ Installation rustup / rustc (~1 min) …"); t0 = time.time()
        sh('set -euo pipefail; curl -fsSL ' + RUSTUP_URL + ' | sh -s -- -y --profile minimal')
        if not _rustc_version_ok():
            raise RuntimeError("installation rustc échouée")
        steps.append(("rustc", time.time() - t0))
        print(f"    ✓ {_rustc_version_str()}  ({time.time() - t0:.0f}s)")
    try:
        import bitwuzla  # noqa: F401
        print("  ▸ bitwuzla (Python) déjà présent"); steps.append(("Bitwuzla", 0.0))
    except ImportError:
        print("  ▸ pip install bitwuzla==0.11.1 …"); t0 = time.time()
        subprocess.run([sys.executable, "-m", "pip", "install", "bitwuzla==0.11.1", "-q"], check=True, timeout=600)
        import bitwuzla  # noqa: F401
        steps.append(("Bitwuzla", time.time() - t0))
        print(f"    ✓ bitwuzla 0.11.1  ({time.time() - t0:.0f}s)")
    print("─" * 70)
    for name, dt in steps:
        print(f"  ✓ {name:<12} {'déjà présent' if dt == 0.0 else f'installé en {dt:.0f}s'}")
    print(f"  Environnement prêt en {time.time() - t_all:.0f}s — Lean : {_lean_version_str()} | rustc : {_rustc_version_str()}")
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
    print(f"\n══ {name} ══")
    t0 = time.time()
    code = cli_main([*args, "--name", f"aegis_{name}", "--out", out, "--json", f"{name}.json"])
    status = "ÉCHEC"
    try:
        with open(f"{name}.json") as f:
            status = json.load(f)["result"]["status"]
    except Exception:
        pass
    if status in ("PROVED", "CACHED") and code == 0:
        print(f"  → {out} : OPTIMISÉ + PROUVÉ ({status}) en {time.time() - t0:.1f}s\n")
    elif status == "FAILED":
        print("  → aucun candidat certifié trouvé. Cela ne prouve PAS que la fonction est optimale.\n")
    else:
        print(f"  → {name} : {status} (code CLI {code}) en {time.time() - t0:.1f}s\n")
    return code == 0 and status in ("PROVED", "CACHED")


def _final_table(rows, total_s):
    print("═" * 70)
    print(" RÉCAPITULATIF DE LA DÉMO")
    print("─" * 70)
    print(f"  {'FONCTION':<11} {'STATUT':<9} {'COÛT':>5} {'PREUVE':>7} {'TEMPS':>7}  LIVRABLE")
    print("  " + "─" * 66)
    for name, ok, info, dt in rows:
        status, cost, stage, lean_s = info
        st = (status or "PROVED") if ok else (status if status in ("FAILED", "COST_MISMATCH") else "FAILED")
        cost_s = f"{cost}" if isinstance(cost, int) else "—"
        lean_s = f"{lean_s:.1f}s" if isinstance(lean_s, (int, float)) else "—"
        art = f"Optimized_{name}.lean" if ok else "aucun (pas de preuve)"
        print(f"  {name:<11} {st:<9} {cost_s:>5} {lean_s:>7} {dt:>6.1f}s  {art}")
    print("─" * 70)
    print(f"  Total : {sum(1 for _, ok, _, _ in rows if ok)}/{len(rows)} optimisées + prouvées — {total_s:.1f}s")
    arts = sorted(f for f in os.listdir(".") if f.startswith("Optimized_") and f.endswith(".lean"))
    if arts:
        print("  Fichiers de preuve recompilables (`lean <fichier>`) :")
        for a in arts:
            print(f"    • {a} ({os.path.getsize(a)} octets)")
    print("═" * 70)


def main():
    t_start = time.time()
    if "--menu" in sys.argv:
        install_all()
        sys.argv.remove("--menu")
        sys.argv[0] = os.path.join(os.path.dirname(os.path.abspath(__file__)), "menu.py")
        import menu
        return menu.main()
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
            print(f"  ✗ {name} : {type(e).__name__} : {e}"); ok = False
        rows.append((name, ok, _demo_info(f"{name}.json"), time.time() - t0))
    _final_table(rows, time.time() - t_start)
    return 0 if sum(1 for _, ok, _, _ in rows if ok) == len(DEMOS) else 1


if __name__ == "__main__":
    sys.exit(main())
