#!/usr/bin/env python3
"""Lanceur tout-en-un pour Google Colab (ou toute machine nue).

Installe l'environnement (rustc, Bitwuzla, Lean 4.28.0) puis :
  • sans argument  → suite de démonstration (4 fonctions inédites,
                     découverte from scratch + preuve Lean 4) ;
  • avec arguments → passage direct au CLI V13 :
        python colab_v13.py --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
        python colab_v13.py --wat kernel.wat
        python colab_v13.py --ll kernel.ll --out Optimized.lean

Livrable : Optimized.lean (théorèmes bv_decide + audit #print axioms),
recompilable tel quel avec Lean v4.28.0.

Utilisation dans Colab :
    !git clone https://github.com/ZeroxLeVrai/https-github.com-ZeroxLeVrai-Erdos688RUSTProjectAlpha.git
    %cd https-github.com-ZeroxLeVrai-Erdos688RUSTProjectAlpha
    !python colab_v13.py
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
    ("mul73",   ["--spec", "mul:0,4", "--consts", "0,1,3,73",
                 "--max-cost", "4", "--smt-instrs", "4"]),
    ("mul45",   ["--spec", "mul:0,6", "--consts", "0,1,2,3,5,45",
                 "--max-cost", "4", "--smt-instrs", "4"]),
    ("isolate", ["--expr", "(x ^ (x & (x - 1)))", "--arity", "1",
                 "--max-cost", "3", "--smt-instrs", "3"]),
    ("avg_floor", ["--expr", "((x & y) + ((x ^ y) >> 1))", "--arity", "2",
                   "--max-cost", "4", "--smt-instrs", "4"]),
]


def sh(cmd, timeout=1800):
    """Exécute une commande ; lève CalledProcessError en cas d'échec."""
    return subprocess.run(cmd, shell=True, executable="/bin/bash",
                          capture_output=True, text=True, timeout=timeout,
                          check=True, env=os.environ.copy())


def _lean_version_ok():
    if shutil.which("lean") is None:
        return False
    try:
        r = subprocess.run(["lean", "--version"], capture_output=True,
                           text=True, timeout=120, check=True)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError):
        return False
    return "4.28.0" in (r.stdout + r.stderr)


def _rustc_version_ok():
    if shutil.which("rustc") is None:
        return False
    try:
        r = subprocess.run(["rustc", "--version"], capture_output=True,
                           text=True, timeout=120, check=True)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired, OSError):
        return False
    return r.stdout.strip().startswith("rustc")


def install_all():
    os.environ["PATH"] = (f"{HOME}/.elan/bin:{HOME}/.cargo/bin:"
                          + os.environ.get("PATH", ""))
    print("═" * 70)
    print(" V13 — installation de l'environnement")
    print("═" * 70)
    if _lean_version_ok():
        print("  ▸ Lean déjà présent :", subprocess.run(
            ["lean", "--version"], capture_output=True, text=True).stdout.strip())
    else:
        print("  ▸ Installation elan / Lean 4.28.0 (~1 min) ...")
        sh('set -euo pipefail; curl -fsSL ' + ELAN_URL
           + ' | sh -s -- -y --default-toolchain ' + LEAN_VERSION)
        if not _lean_version_ok():
            raise RuntimeError("installation Lean 4.28.0 échouée — "
                               "lean --version n'annonce pas 4.28.0")
        print("    lean :", subprocess.run(["lean", "--version"],
                                         capture_output=True, text=True).stdout.strip())
    if _rustc_version_ok():
        print("  ▸ rustc déjà présent :", subprocess.run(
            ["rustc", "--version"], capture_output=True, text=True).stdout.strip())
    else:
        print("  ▸ Installation rustup / rustc (~1 min) ...")
        sh('set -euo pipefail; curl -fsSL ' + RUSTUP_URL
           + ' | sh -s -- -y --profile minimal')
        if not _rustc_version_ok():
            raise RuntimeError("installation rustc échouée")
        print("    rustc :", subprocess.run(["rustc", "--version"],
                                           capture_output=True, text=True).stdout.strip())
    try:
        import bitwuzla  # noqa: F401
        print("  ▸ bitwuzla (Python) déjà présent")
    except ImportError:
        print("  ▸ pip install bitwuzla==0.11.1 ...")
        subprocess.run([sys.executable, "-m", "pip", "install", "bitwuzla==0.11.1"],
                       check=True, timeout=600)
        import bitwuzla  # noqa: F401
        print("    bitwuzla installé")


def run_demo(name, args):
    import json
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                    "v13"))
    from cli import main as cli_main
    out = f"Optimized_{name}.lean"
    print(f"\n══ {name} ══")
    t0 = time.time()
    code = cli_main([*args, "--name", f"colab_{name}", "--out", out,
                     "--json", f"{name}.json"])
    status = "ÉCHEC"
    try:
        with open(f"{name}.json") as f:
            status = json.load(f)["result"]["status"]
    except Exception:
        pass
    if status in ("PROVED", "CACHED") and code == 0:
        print(f"  → {out} : OPTIMISÉ + PROUVÉ ({status}) "
              f"en {time.time() - t0:.1f}s\n")
    elif status == "FAILED":
        print("  → aucun candidat certifié trouvé dans cette recherche. "
              "Cela ne prouve PAS que la fonction est optimale.\n")
    else:
        print(f"  → {name} : {status} (code CLI {code}) "
              f"en {time.time() - t0:.1f}s\n")
    return code == 0 and status in ("PROVED", "CACHED")



def main():
    install_all()
    if len(sys.argv) > 1:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        "v13"))
        from cli import main as cli_main
        return cli_main(sys.argv[1:])
    ok = 0
    for name, args in DEMOS:
        try:
            ok += run_demo(name, args)
        except Exception as e:
            print(f"  ✗ {name} : {type(e).__name__} : {e}")
            ok += 0
    print("═" * 70)
    print(f" DÉMO TERMINÉE : {ok}/{len(DEMOS)} fonctions optimisées + prouvées")
    print(" Livrables : Optimized_*.lean (Lean 4.28 : `lean Optimized_*.lean`)")
    print("═" * 70)
    return 0 if ok == len(DEMOS) else 1


if __name__ == "__main__":
    sys.exit(main())
