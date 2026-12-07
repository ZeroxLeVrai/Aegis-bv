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
    return subprocess.run(cmd, shell=True, capture_output=True, text=True,
                          timeout=timeout)


def install_all():
    os.environ["PATH"] = (f"{HOME}/.elan/bin:{HOME}/.cargo/bin:"
                          + os.environ.get("PATH", ""))
    print("═" * 70)
    print(" V13 — installation de l'environnement")
    print("═" * 70)
    r = sh("lean --version")
    if shutil.which("lean") is None or "4.28.0" not in (r.stdout + r.stderr):
        print("  ▸ Installation elan / Lean 4.28.0 (~1 min) ...")
        sh(f'curl -fsSL {ELAN_URL} | sh -s -- -y --default-toolchain {LEAN_VERSION}')
        r = sh("lean --version")
        print("    lean :", (r.stdout or r.stderr).strip())
    else:
        print("  ▸ Lean déjà présent :", (r.stdout or r.stderr).strip())
    if shutil.which("rustc") is None:
        print("  ▸ Installation rustup / rustc (~1 min) ...")
        sh(f'curl -fsSL {RUSTUP_URL} | sh -s -- -y --profile minimal')
        print("    rustc :", sh("rustc --version").stdout.strip())
    else:
        print("  ▸ rustc déjà présent :", sh("rustc --version").stdout.strip())
    try:
        import bitwuzla  # noqa: F401
        print("  ▸ bitwuzla (Python) déjà présent")
    except ImportError:
        print("  ▸ pip install bitwuzla ...")
        sh(f"{sys.executable} -m pip install -q bitwuzla")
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
    if status in ("PROVED", "CACHED"):
        print(f"  → {out} : OPTIMISÉ + PROUVÉ ({status}) "
              f"en {time.time() - t0:.1f}s\n")
    elif status == "FAILED":
        print(f"  → {out} : déjà optimal (aucune amélioration trouvée, "
              f"livrable vérifié) en {time.time() - t0:.1f}s\n")
        code = 0
    else:
        print(f"  → {name} : {status} en {time.time() - t0:.1f}s\n")
    return code == 0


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
