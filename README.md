# Erdos688 — Superoptimiseur BitVec 64 certifié Lean 4 (V13)

Pipeline CEGIS généraliste qui **découvre from scratch** des programmes BitVec-64
optimaux pour des fonctions arbitraires (aucun raccourci codé en dur) et les
**certifie** en Lean 4 v4.28.0 : `bv_decide` natif + audit `#print axioms`
en liste blanche (propext, Classical.choice, Quot.sound, Lean.ofReduceBool,
Lean.trustCompiler). Zéro Mathlib, zéro `sorry`.

## Oracles (chaîne de certification)

1. **Test différentiel** — 256 cas aléatoires + cas de base + contre-exemples.
2. **Équivalence symbolique Bitwuzla QF_BV** — UNSAT = preuve.
3. **Lean 4 `bv_decide`** — théorème + audit `#print axioms`.

## Étages de découverte

| Étage | Rôle |
|---|---|
| E-graph | Union-Find + hashconsing (style `egg`/`egglog`), saturation + extraction min-coût |
| Moteur Rust `-O3` | 100 % agnostique (spec IR passée par CLI), work-stealing, known-bits (style `souper`) |
| SMT Bitwuzla | synthèse par encodage symbolique opérateurs/registres, contrainte de coût dans le solveur |
| Cache | persistant content-addressed (SHA-256 de l'expression canonique), ne stocke que du déjà-prouvé |

## Usage

```bash
# expression C-like
python3 v13/cli.py --expr "(x ^ (x & (x - 1)))" --arity 1

# WebAssembly Text / LLVM IR
python3 v13/cli.py --wat fonction.wat
python3 v13/cli.py --ll fonction.ll
```

Chaque exécution produit un livrable `Optimized.lean` recompilable tel quel.

## Performance (smoke CI, découverte from scratch + preuve Lean)

5 cibles inédites (`x*73`, `x*45`, isolation du bit de poids faible, hash
rotation-xor, abs sans branchement) découvertes et prouvées en **~15 s** de CI
(~65 s avant la vague d'optimisations : timeouts Bitwuzla réellement appliqués,
budgets SMT stricts, découverte parallélisée, juge Lean en lot).

## Documentation complète

Voir [`v13/README.md`](v13/README.md) : architecture des 13 modules, format IR,
options CLI, structure du cache et description de la CI.
