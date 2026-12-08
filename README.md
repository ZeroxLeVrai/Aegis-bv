# Aegis-bv — Superoptimiseur BitVec multi-largeur certifié Lean 4

[![CI](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml/badge.svg)](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)

Pipeline CEGIS généraliste qui **découvre from scratch** des candidats
optimisés (aucun raccourci codé en dur) et les **certifie** en Lean 4
v4.28.0 : `bv_decide` natif + audit `#print axioms` en liste blanche
(propext, Classical.choice, Quot.sound, Lean.ofReduceBool,
Lean.trustCompiler). Zéro Mathlib, zéro `sorry`.

## Ce qui est prouvé — et ce qui ne l'est pas

1. **Candidat trouvé** — recherche bornée (e-graph + règles apprises, Rust,
   SMT). *Rien n'est prouvé à ce stade.*
2. **Équivalence prouvée** — Bitwuzla QF_BV (UNSAT) puis Lean `bv_decide`,
   pour TOUTES les entrées de la largeur choisie. `--demanded` n'affaiblit
   jamais la preuve : le moteur n'accepte une égalité masquée que si les
   known-bits prouvent des zéros hors masque des deux côtés (garde sonore),
   et la chaîne complète re-prouve l'égalité pleine.
3. **Minimalité** — NON établie en général (budgets/coûts max/timeouts).

Coût : Mul=5, reste=1 — modèle ABSTRAIT, pas des cycles CPU.

## V17 « Aegis-Titan » — performance + rigueur

Fusion des deux vagues V16 (pool persistant + avortement précoce) et
corrections de rigueur supplémentaires. Gains mesurés sur un port C du cœur
chaud (gcc `-O3 -march=native`, 1 worker, parcours exhaustifs identiques ;
chaque `FOUND` re-vérifié égal sur les 176 lanes) :

| Cible | V15 | V16 | Gain |
|---|---|---|---|
| `x*73` (coût 4) | 3.31 s | 0.67 s | ×5.0 |
| `x*45` (coût 4) | 15.44 s | 3.08 s | ×5.0 |
| `rot_hash` (exhaustif) | 1.24 s | 0.26 s | ×4.8 |
| `abs` (coût 3) | 0.025 s | 0.010 s | ×2.4 |
| `avg_floor` (exhaustif) | 12.21 s | 2.21 s | ×5.5 |
| budget 2000 (allocation) | 159 ms | 29 ms | ×6 |

Moyenne géométrique ≈ **×4.7** par worker. Leviers :

- **Pool persistant + `Barrier` par niveau** : threads et tables de dédup
  créés UNE fois pour tous les niveaux (minimalité du coût préservée).
- **Avortement précoce par lane** : rejet dès la première lane contredisant
  les known-bits cible. *Heuristique de complétude* → actif uniquement sur le
  chemin heuristique (`EXHAUSTED_WITH_HEURISTIC_DEDUP` honnête). Le chemin
  `prove_minimality` garde l'évaluation pleine + pruning exacts/symboliques.
- **Lanes actives** : eval/hachage sur `16 + cexs` lanes ; le padding `(0,0)`
  est redondant avec la lane 0 → contrat `FOUND` (égal sur 176) préservé.
- **Table de transposition adaptative** (`--seen-bits`) : dimensionnée par le
  budget de nœuds (plus de `memset` de 36 Mo par worker/niveau).
- **Redondance exacte avant eval** (identités known-bits) — sonore pour la
  minimalité.
- **CEGIS tiède côté SMT** : points aléatoires déterministes ajoutés au jeu
  initial → moins de tours SAT complets.
- **Cache thread-safe** : verrou sur les écritures + `_invalidate` recharge
  frais (n'écrase plus un store concurrent).
- **Correctif critique frontend LLVM** : quantités de shift collectées en
  passe 1 (le bug V15 donnait 255/256 sorties fausses sur `add` puis `shl`).
- **Scanner anti-sur-souscription** (`--engine-threads`), CI caches,
  `ci_smoke` cache réellement réutilisable.

Reproduire : `python bench.py` (ou `--compare /chemin/v15_engine`).
Aucune version de sémantique/coût bumpée : caches et règles restent valides.

## Fonctionnalités

- **Constantes magiques libres** (`--free-consts K`) : Bitwuzla synthétise les
  instructions ET la valeur exacte de K constantes, puis Lean certifie.
- **Demanded-Bits** (`--demanded 0xFF` ou `auto`, style google/souper) avec
  garde known-bits sonore.
- **Multi-largeur** `--width 8|16|32|64|128` + **SIMD 4×32** (`vadd32`,
  `vsub32`, `vxor128`, `vshl32`, `vpshufb`), prouvés en Lean par tranches
  `BitVec.extractLsb'` / `++`. Rust = chemin rapide 64 bits.
- **Règles auto-apprises** (style egglog) : chaque preuve Lean OK alimente
  `v13/.cache/learned_rules.json` (audit `lean_sha`), rejouées en < 1 ms.
- **Scanner multi-blocs** `--scan-file programme.ll|.wat` → `Certified_Project.lean`
  + rapport JSON. Certificats PAR BLOC.
- Frontends étendus : `icmp`/`select` en LLVM (typage i1) et WAT.

## Test rapide — UNE seule commande (Colab)

```python
!curl -fsSL -o /tmp/v13boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/colab_boot.py && python /tmp/v13boot.py
```

Variantes :

```python
!git clone --depth 1 https://github.com/ZeroxLeVrai/Aegis-bv.git && cd Aegis-bv && python colab_v13.py
!python colab_v13.py --menu
```

Ta propre fonction :

```python
!python colab_v13.py --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
!python colab_v13.py --expr "(x + 1)" --width 32
!python colab_v13.py --wat kernel.wat
!python colab_v13.py --ll kernel.ll --out Optimized.lean
```

## Oracles (chaîne de certification)

1. Test différentiel (base + aléatoire + contre-exemples).︇
2. Équivalence symbolique Bitwuzla QF_BV — UNSAT = preuve.
3. Lean 4 `bv_decide` — théorème + audit `#print axioms`.︍

## Usage

```bash
python3 v13/cli.py --expr "(x ^ (x & (x - 1)))" --arity 1
python3 v13/cli.py --expr "(x * 73)" --free-consts 1
python3 v13/cli.py --expr "((x + 1) & 0xFF)" --demanded auto
python3 v13/cli.py --expr "(x + 1)" --width 32
python3 v13/cli.py --scan-file programme.ll --engine-threads 2
python bench.py --quick
```

Codes retour : `0` artefact écrit et revérifié,⁮ `2` échec (ne prouve PAS
l'optimalité), `3` incohérence de coût,︍ `4` re-vérification Lean échouée.‪

## Documentation complète

Voir [`v13/README.md`](v13/README.md) : architecture des modules,‬ format IR,
options CLI, cache, règles apprises, CI.
