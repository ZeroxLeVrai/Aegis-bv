#!/usr/bin/env python3
"""Interface interactive V13 — menu tout-en-un.

    python menu_v13.py

Six modes :
  1. Optimiser une fonction     (superoptimiseur certifié Lean 4)
  2. Analyser un nombre         (binaire, popcount, parité, bit faible, rotations)
  3. Balayer une plage A→B      (tous les popcounts + statistiques)
  4. Démo certifiée             (4 fonctions inédites optimisées + prouvées)
  5. Scanner les constantes     (coût optimal de x*k pour k de A à B)
  6. À propos                   (les 3 oracles, Lean 4, comment ça marche)

Fonctionne tel quel dans Colab (les `input()` s'affichent dans la cellule)
ou dans un terminal Linux/Mac.
"""

import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "v13"))

MASK = (1 << 64) - 1


def banner(title):
    print("\n╔" + "═" * 62 + "╗")
    print(f"║ {title:<60} ║")
    print("╚" + "═" * 62 + "╝")


def ask_int(prompt, default=None):
    txt = input(prompt).strip().replace(" ", "")
    if not txt and default is not None:
        return default
    try:
        return int(txt, 0) & MASK
    except ValueError:
        print("  ⚠ entrée invalide — recommence (décimal ou 0x… hex)")
        return ask_int(prompt, default)


def ask_restart():
    return input("\n↩ Entrée pour revenir au menu (q + Entrée pour quitter) : ").strip().lower() != "q"


# ─── Mode 1 : superoptimiseur ────────────────────────────────────────────────

def mode_optimize():
    banner("MODE 1 — OPTIMISER UNE FONCTION (superoptimiseur certifié)")
    print("Le pipeline découvre le programme le moins cher équivalent à ta")
    print("spécification, puis le PROUVE : Bitwuzla (équivalence symbolique)")
    print("puis Lean 4 bv_decide + audit #print axioms.\n")
    print("  a) expression C-like   ex : (x ^ (x & (x - 1)))")
    print("  b) fichier WebAssembly (.wat)")
    print("  c) fichier LLVM IR (.ll)")
    choice = input("\nTon choix (a/b/c) : ").strip().lower()
    from cli import main as cli_main
    if choice == "a":
        expr = input("Expression (variables x et y) : ").strip() or "(x ^ (x & (x - 1)))"
        arity = 2 if "y" in expr else 1
        consts = input("Constantes utiles [0,1] (ex : 0,1,3,73) : ").strip() or "0,1"
        mc = input("Coût max de recherche [4] : ").strip() or "4"
        cli_main(["--expr", expr, "--arity", str(arity), "--consts", consts,
                  "--max-cost", mc, "--smt-instrs", mc,
                  "--name", "menu", "--out", "Optimized.lean"])
    elif choice in ("b", "c"):
        path = input("Chemin du fichier : ").strip()
        flag = "--wat" if choice == "b" else "--ll"
        cli_main([flag, path, "--out", "Optimized.lean"])
    else:
        print("  ⚠ choix inconnu")
        return


# ─── Mode 2 : analyse d'un nombre ────────────────────────────────────────────

def popcount(v):
    return bin(v).count("1")


def mode_analyze():
    banner("MODE 2 — ANALYSER UN NOMBRE")
    print("Toutes les propriétés binaires d'un entier 64 bits.")
    print("Formats acceptés : 73, 0x9E3779B97F4A7C15, 0b1010…\n")
    v = ask_int("Nombre à analyser : ")
    b = format(v, "064b")
    print(f"\n  décimal      : {v}")
    print(f"  hexadécimal  : 0x{v:016X}")
    print(f"  binaire      : {b[:8]} {b[8:16]} {b[16:24]} {b[24:32]}")
    print(f"                 {b[32:40]} {b[40:48]} {b[48:56]} {b[56:64]}")
    pc = popcount(v)
    print(f"\n  nombre de 1 (popcount) : {pc}")
    print(f"  nombre de 0            : {64 - pc}")
    print(f"  parité (1 si impair)   : {pc & 1}")
    print(f"  bits à 1 (positions)   : {[i for i in range(64) if (v >> i) & 1]}")
    low = v & (~v + 1 & MASK)
    print(f"\n  bit de poids faible isolé (x & -x) : {low} (0x{low:X})")
    print(f"  zéros à droite (trailing)          : {(low.bit_length() - 1) if v else 64}")
    print(f"  zéros à gauche (leading)           : {64 - v.bit_length() if v else 64}")
    if v:
        k = ask_int("Rotation gauche de k bits [7] : ", default=7) & 63
        rl = ((v << k) | (v >> (64 - k))) & MASK if k else v
        rr = ((v >> k) | (v << (64 - k))) & MASK if k else v
        print(f"\n  rotation gauche de {k} : 0x{rl:016X} (popcount {popcount(rl)})")
        print(f"  rotation droite de {k} : 0x{rr:016X} (popcount {popcount(rr)})")
    print(f"\n  x & (x - 1) supprime le bit 1 le plus bas : {v & (v - 1)}")
    print(f"  inverse de tous les bits (~x)             : {~v & MASK}")


# ─── Mode 3 : balayage de plage ──────────────────────────────────────────────

def mode_scan():
    banner("MODE 3 — BALAYER UNE PLAGE  A → B")
    print("Mesure le nombre de 1 (popcount) de CHAQUE nombre de la plage,")
    print("avec statistiques et histogramme. (Plages ≤ 1 000 000 valeurs.)\n")
    a = ask_int("Début A : ")
    b = ask_int("Fin B   : ", default=a + 99)
    if b < a:
        a, b = b, a
    n = b - a + 1
    if n > 1_000_000:
        print(f"  ⚠ plage trop grande ({n} valeurs) — tronquée à 1 000 000")
        b = a + 999_999
        n = 1_000_000
    counts = [popcount(v) for v in range(a, b + 1)]
    total = sum(counts)
    print(f"\n  plage            : [{a} … {b}]  ({n} valeurs)")
    print(f"  bits à 1 totaux  : {total}")
    print(f"  moyenne          : {total / n:.2f} bits par nombre")
    print(f"  min / max        : {min(counts)} / {max(counts)}")
    perfect = [v for v, c in zip(range(a, b + 1), counts) if c == 1]
    print(f"  puissances de 2 dans la plage : {len(perfect)}"
          + (f" → {perfect[:8]}{' …' if len(perfect) > 8 else ''}" if perfect else ""))
    print("\n  histogramme (bits à 1 → nombre de valeurs) :")
    hist = {}
    for c in counts:
        hist[c] = hist.get(c, 0) + 1
    scale = 40 / max(hist.values())
    for c in sorted(hist):
        bar = "█" * max(1, round(hist[c] * scale))
        print(f"    {c:2d} │ {bar} {hist[c]}")
    show = input("\n  Afficher le détail (popcount de chaque nombre) ? [o/N] : ").strip().lower()
    if show == "o":
        for v, c in zip(range(a, b + 1), counts):
            print(f"    {v:>10d} (0x{v:08X}) → {c} bit(s) à 1"
                  + ("   ← puissance de 2" if c == 1 else ""))


# ─── Mode 5 : scanner les constantes ─────────────────────────────────────

def mode_scan_consts():
    banner("MODE 5 — SCANNER LES CONSTANTES : coût optimal de x*k")
    print("Pour chaque constante k de A à B, le moteur Rust recherche de façon")
    print("EXHAUSTIVE le programme le moins cher qui calcule x*k sans mul")
    print("(coûts Mul=5, autres=1). Le coût affiché est donc optimal au sein")
    print("de la limite de recherche : k affiché 5 = le mul direct est déjà")
    print("le meilleur connu. Chaque ligne peut ensuite être certifiée Lean 4")
    print("individuellement via le mode 1 (--spec).")
    print("Exemple : 45 → ((x<<<3)+x)<<<2 + ((x<<<3)+x), coût 4.\n")
    a = ask_int("Constante de départ A [1] : ", default=1)
    b = ask_int("Constante de fin B   [64] : ", default=64)
    if b < a:
        a, b = b, a
    n = b - a + 1
    if n > 1024:
        print(f"  ⚠ {n} constantes — tronqué à 1024")
        b = a + 1023
        n = 1024
    from concurrent.futures import ThreadPoolExecutor
    import engine
    from ir import parse_spec_ir

    spec = parse_spec_ir("mul:0,3")

    def cost_of(k):
        if k == 1:
            return k, 0  # x*1 = x : identité, aucun instruction
        prog, cost = engine.run_engine(spec, [0, 1, k], 1, max_cost=4,
                                       node_budget=20_000_000,
                                       retry_noseen=False, timeout=20)
        return k, (cost if prog is not None else 5)

    print(f"\n  Recherche exhaustive pour {n} constantes (5 cœurs en parallèle)…")
    results = []
    done = 0
    with ThreadPoolExecutor(max_workers=min(5, (os.cpu_count() or 1))) as ex:
        for k, c in ex.map(cost_of, range(a, b + 1)):
            results.append((k, c))
            done += 1
            if done % max(1, n // 10) == 0 or done == n:
                print(f"    … {done}/{n}")

    by_cost = {}
    for k, c in results:
        by_cost.setdefault(c, []).append(k)
    print("\n  COÛT  ║  CONSTANTES")
    print("  ──────╫──────────────────────────────────────────────")
    for c in sorted(by_cost):
        ks = by_cost[c]
        head = ", ".join(str(k) for k in ks[:12])
        more = f" … (+{len(ks) - 12})" if len(ks) > 12 else ""
        print(f"   {c:2d}   ║  {head}{more}")
    print("\n  Histogramme des coûts :")
    scale = 40 / max(len(v) for v in by_cost.values())
    for c in sorted(by_cost):
        bar = "█" * max(1, round(len(by_cost[c]) * scale))
        print(f"    coût {c} │ {bar} {len(by_cost[c])}")
    cheap = sum(1 for _, c in results if c <= 2)
    print(f"\n  ★ {cheap}/{n} constantes calculables en ≤ 2 instructions")
    print("    (powers of 2 → 1 shift ; k = 2^m ± 1 → shift+add/sub ;")
    print("     les autres passent par des décompositions binaires plus longues)")


# ─── Mode 4 : démo certifiée ─────────────────────────────────────────────

def mode_demo():
    banner("MODE 4 — DÉMO CERTIFIÉE (4 fonctions inédites)")
    print("Le pipeline complet : e-graph → moteur Rust -O3 → SMT Bitwuzla →")
    print("juge Lean 4. Chaque fonction est optimisée FROM SCRATCH puis prouvée.\n")
    from colab_v13 import DEMOS, run_demo
    ok = 0
    for name, args in DEMOS:
        try:
            ok += run_demo(name, args)
        except Exception as e:
            print(f"  ✗ {name} : {type(e).__name__} : {e}")
    print(f"\n  ★ {ok}/{len(DEMOS)} démos réussies — livrables Optimized_*.lean")


# ─── Mode 5 : à propos ───────────────────────────────────────────────────────

def mode_about():
    banner("MODE 5 — À PROPOS : COMMENT ÇA MARCHE")
    print("""
Le projet est un SUPEROPTIMISEUR : tu donnes une fonction, il trouve le
programme de bits (add, sub, mul, xor, and, or, shifts, rotations,
comparaisons, select) LE MOINS CHER qui fait exactement la même chose.

Chaîne de certification — un candidat n'est JAMAIS cru sur parole :
  1. Test différentiel    : 256 entrées aléatoires + cas extrêmes.
  2. Bitwuzla (SMT QF_BV) : équivalence SYMBOLIQUE — unsat = preuve.
  3. Lean 4 bv_decide     : théorème vérifié par le noyau Lean, avec audit
     `#print axioms` (liste blanche stricte, zéro Mathlib, zéro sorry).

Les étages de découverte :
  • E-graph (style egg) : réécritures algébriques, extraction min-coût.
  • Moteur Rust -O3     : recherche exhaustive parallèle + known-bits
    (style google/souper).
  • SMT Bitwuzla        : synthèse de séquences inédites jusqu'à 6
    instructions, contrainte de coût dans le solveur.

Chaque exécution produit un fichier Optimized.lean recompilable tel quel :
la preuve vit dans le fichier, pas dans le programme qui l'a trouvée.

Références : google/souper, egraphs-good/egg, AliveToolkit/alive2,
bitwuzla/bitwuzla, bytecodealliance/wasmtime, leanprover/lean4.
""")


# ─── Boucle principale ───────────────────────────────────────────────────────

MENU = """
  ┌──────────────────────────────────────────────────────────┐
  │   V13 — Superoptimiseur BitVec 64 certifié Lean 4        │
  ├──────────────────────────────────────────────────────────┤
  │   1  🚀  Optimiser une fonction (superoptimiseur)        │
  │   2  🔍  Analyser un nombre (binaire, popcount…)         │
  │   3  📊  Balayer une plage A → B (tous les popcounts)    │
  │   4  🧪  Démo certifiée (4 fonctions inédites)           │
  │   5  📈  Scanner les constantes (coût optimal de x*k)    │
  │   6  ❓  À propos — comment ça marche                    │
  │   q  Quitter                                             │
  └──────────────────────────────────────────────────────────┘
"""
MODES = {"1": mode_optimize, "2": mode_analyze, "3": mode_scan,
         "4": mode_demo, "5": mode_scan_consts, "6": mode_about}


def main():
    from colab_v13 import install_all
    install_all()
    while True:
        print(MENU)
        choice = input("  Ton choix : ").strip().lower()
        if choice == "q":
            print("\n  À bientôt — les livrables Optimized_*.lean restent valides.")
            return 0
        fn = MODES.get(choice)
        if fn is None:
            print("  ⚠ choix inconnu — entre 1-6 ou q")
            continue
        t0 = time.time()
        try:
            fn()
        except KeyboardInterrupt:
            print("\n  ⏹ interrompu")
        except Exception as e:
            print(f"\n  ✗ erreur : {type(e).__name__} : {e}")
        print(f"\n  ({time.time() - t0:.1f}s)")
        if not ask_restart():
            print("\n  À bientôt — les livrables Optimized_*.lean restent valides.")
            return 0


if __name__ == "__main__":
    sys.exit(main())
