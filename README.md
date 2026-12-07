# Erdos688 — Superoptimiseur BitVec 64 certifié Lean 4 (V13)

Pipeline CEGIS généraliste qui **découvre from scratch** des candidats
optimisés sur le sous-ensemble BitVec-64 supporté (aucun raccourci codé en
dur) et les **certifie** en Lean 4 v4.28.0 : `bv_decide` natif + audit
`#print axioms` en liste blanche (propext, Classical.choice, Quot.sound,
Lean.ofReduceBool, Lean.trustCompiler). Zéro Mathlib, zéro `sorry`.

## Ce qui est prouvé — et ce qui ne l'est pas

Trois niveaux à ne pas confondre :

1. **Candidat trouvé** — la recherche (e-graph, moteur Rust, SMT) a produit
   un programme moins cher selon le modèle de coût abstrait. *Rien n'est
   prouvé à ce stade.*
2. **Équivalence prouvée** — Bitwuzla QF_BV (UNSAT) puis Lean 4 `bv_decide`
   démontrent que le candidat calcule EXACTEMENT la même fonction que la
   spécification, pour toutes les entrées 64 bits.
3. **Minimalité** — NON établie en général. La recherche est BORNÉE
   (coût max, budget de nœuds, timeout) : « aucun candidat plus cher trouvé »
   ne prouve pas l'absence de programme meilleur. Un statut `EXHAUSTED`
   n'est affirmé que dans les cas où le domaine borné a réellement été
   épuisé sans pruning heuristique.

Le modèle de coût (Mul=5, autres opérations=1) est un modèle ABSTRAIT de
recherche : il ne représente ni des cycles CPU ni une performance matérielle.

## Test rapide — UNE seule commande (Colab)

Colle cette **unique ligne** dans une cellule Colab : elle récupère le dépôt,
l'installe et ouvre l'**interface interactive** (menu 6 modes — optimiser une
fonction, analyser un nombre, balayer une plage, démo certifiée, scanner les
constantes, à propos) :

```python
!curl -fsSL -o /tmp/v13boot.py https://raw.githubusercontent.com/ZeroxLeVrai/https-github.com-ZeroxLeVrai-Erdos688RUSTProjectAlpha/main/colab_boot.py && python /tmp/v13boot.py
```

Le premier lancement installe l'environnement (Lean 4.28, rustc, Bitwuzla,
~2 min, chronométré et vérifié), puis le menu s'ouvre. Les lancements suivants
sont immédiats (dépôt mis à jour automatiquement, outils déjà présents).

Variantes :

```python
# démo automatique (4 fonctions inédites, sans menu) :
!git clone --depth 1 https://github.com/ZeroxLeVrai/https-github.com-ZeroxLeVrai-Erdos688RUSTProjectAlpha.git && cd https-github.com-ZeroxLeVrai-Erdos688RUSTProjectAlpha && python colab_v13.py

# interface interactive depuis un dépôt déjà cloné :
!python colab_v13.py --menu
```

Résultat attendu : un **récapitulatif** par fonction (statut, coût candidat,
temps de preuve Lean) et un livrable `Optimized_*.lean` par fonction prouvée,
recompilable tel quel (`!lean Optimized_mul73.lean`).

Ta propre fonction (après le clonage ci-dessus) :

```python
!python colab_v13.py --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
!python colab_v13.py --wat kernel.wat      # WebAssembly Text
!python colab_v13.py --ll kernel.ll        # LLVM IR
```

## Mode interactif — interface guidée

```python
!python menu_v13.py
```

Menu à 6 entrées : **1** optimiser une fonction (superoptimiseur),
**2** analyser un nombre (binaire, popcount, parité, rotations…),
**3** balayer une plage A→B (tous les popcounts + statistiques),
**4** démo certifiée, **5** scanner les constantes (coût candidat de `x*k`
pour k de A à B, recherche bornée, chaque candidat vérifié par Bitwuzla),
**6** à propos (les 3 oracles expliqués).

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
En cas d'échec (`FAILED`, code retour 2), aucun fichier Lean n'est écrit :
l'absence de candidat certifié ne prouve PAS que la fonction est optimale.

Codes retour CLI : `0` artefact écrit et revérifié, `2` échec (aucun
candidat certifié), `3` incohérence de coût, `4` échec de re-vérification
Lean. Les frontends couvrent des SOUS-ENSEMBLES stricts : expressions
C-like arithmétiques/binaires sur x et y ; WAT : une seule fonction avec
une expression folded i64 (pas de blocs, boucles, appels, locals) ;
LLVM IR : un seul basic block SSA linéaire i64 sans branches, phi, flags
`nuw`/`nsw` ni shifts dynamiques — tout le reste est rejeté explicitement.

## Performance (smoke CI, découverte from scratch + preuve Lean)

5 cibles inédites (`x*73`, `x*45`, isolation du bit de poids faible, hash
rotation-xor, abs sans branchement) découvertes et prouvées en **~15 s** de CI
(~65 s avant la vague d'optimisations : timeouts Bitwuzla réellement appliqués,
budgets SMT stricts, découverte parallélisée, juge Lean en lot).

## Documentation complète

Voir [`v13/README.md`](v13/README.md) : architecture des 13 modules, format IR,
options CLI, structure du cache et description de la CI.
