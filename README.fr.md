# Aegis-bv

[English](README.md) | [Français](README.fr.md) — version française

[![CI](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml/badge.svg)](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)

Aegis-bv est un superoptimiseur BitVec multi-largeur (8/16/32/64/128 bits)
certifié Lean 4, dans l'esprit de [Souper](https://github.com/google/souper),
[Minotaur](https://github.com/minotaur-toolkit/minotaur) et
[Alive2](https://github.com/AliveToolkit/alive2). Étant donné une
spécification, le pipeline CEGIS **découvre from scratch** un programme
équivalent moins cher et **certifie** l'équivalence en Lean 4 v4.28.0 :
`bv_decide` natif + audit `#print axioms` en liste blanche. Zéro Mathlib,
zéro `sorry`.

## Aegis-bv v25 — « Next-Gen Verified Superoptimizer » (25.0.0-alpha.1)

La v25 transforme Aegis-bv en écosystème superoptimiseur vérifié 1-clic :
division/modulo par constante via les nombres magiques de
Granlund–Montgomery (`udiv`/`urem` coût 20 → 6–15, largeurs 8/16/32/64 +
pow2 jusqu'à 128), extraction e-graph exacte par coût DAG
(branch-and-bound), benchmark matériel avant/après (`--bench-vs-llvm` via
llvm-mca), optimiseur natif de crates Rust (`cargo-aegis`), GitHub Action
réutilisable et playground web temps réel — tout est fail-closed, tout est
certifié Lean 4.

**Empreinte & capacités** (comparaison de fonctionnalités uniquement —
aucune revendication de supériorité) :

| Aspect               | Aegis-bv v25                     | Minotaur                | Souper              |
|----------------------|----------------------------------|-------------------------|---------------------|
| Empreinte            | Python pur stdlib (+ moteur Rust embarqué compilé à la volée) | toolchain LLVM complète | LLVM + solveur      |
| Installation         | `pip install .`                  | pass LLVM + toolkit     | build from source   |
| Certificats          | Lean 4 `bv_decide` + `#print axioms` | fixpoint Alive2     | aucun               |
| Div/mod par constante| magic mulhu (Granlund–Montgomery, test de validité exact O(1)) | via InstCombine | — |
| Intégration CI       | `action.yml` composite officielle | manuelle                | manuelle            |
| Interactif           | CLI + menu (EN/FR) + playground web | —                     | —                   |

### Démarrage 1-clic

```bash
# Optimiser un crate Rust entier (CARGO_TARGET_DIR isolé, votre target/
# n'est jamais sali), certificat dans proofs/aegis_certified.lean :
cargo-aegis /chemin/crate --emit-rust aegis_opt.rs

# Playground web temps réel (localhost uniquement, zéro dépendance) :
aegis-playground --port 8000
```

Dans n'importe quel dépôt GitHub :

```yaml
- uses: ZeroxLeVrai/Aegis-bv@main
  with:
    files: |
      kernel.ll
      math.ll
    profile: max        # eco | balanced | max | extreme
    max-cost: '6'
    lean-db: 'false'    # mine d'or Lean 4 optionnelle (strictement opt-in)
    vectorize-mem: 'true'
```

Démo Colab en une commande :

```python
!curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py
```

## Architecture

- **Frontend** : expressions CLI, LLVM IR (`--ll`), WAT (`--wat`) ; largeurs
  8, 16, 32, 64 et 128 bits.
- **E-graph** (style egg) : identités Hacker's Delight sonores, règles
  apprises, analyse known-bits ; extraction avec partage des coûts DAG
  (chaque e-classe fille comptée une seule fois).
- **Moteur Rust** (`-O3 + LTO fat + panic=abort`, sans Cargo) : évaluation
  16 lanes L1 d'abord, coupe registre mort, ordre canonique des
  instructions indépendantes, neutres/absorbants sonores, cancels étendus,
  table de dédup partagée lock-free, moteurs multi-largeur 8/16/32/128,
  chaînes const-mul natives.
- **SMT** : équivalence symbolique Bitwuzla QF_BV, ordre strict des
  constantes magiques libres, watchdog à worker persistant, encodage par
  localisation optionnel (`AEGIS_SMT_LOC=1`).
- **Étages de découverte** : candidats e-graph, énumération Rust ∥ CEGIS
  Bitwuzla (course, désactivable par `--no-race`), chaînes const-mul,
  propositions `lut3` et SWAR→SIMD.
- **Juge Lean 4** : théorèmes `bv_decide`, preuve en lot avec repli
  dichotomique portable, théorèmes conditionnels (`nsw`/`nuw`/`exact`,
  diamants) sous `--ll-flags`.
- **Diagnostiqueur d'échec** (`diagnose.py`) : chaque exécution `FAILED`
  rapporte un code machine actionnable (`TRIVIAL_COST`,
  `PROVED_UNSAT_IN_SPACE`, `MISSING_MAGIC_CONST`, `BUDGET_OR_TIMEOUT` ou
  aucun) et une commande CLI suggérée — cela ne change jamais le statut et
  ne prétend jamais prouver l'optimalité.
- **Exports** : C99 / Rust / SIMD fail-closed, refusés si le résultat
  n'est pas entièrement prouvé.

## Comparaison

Comparaison de fonctionnalités uniquement ; les benchmarks avec entrées et
budgets identiques relèvent d'un protocole séparé, et aucune revendication
de supériorité n'est faite ici.

| Aspect                | Aegis-bv                          | Minotaur                          | Souper                    |
|-----------------------|-----------------------------------|-----------------------------------|---------------------------|
| Domaine               | BitVec (exprs / LLVM IR / WAT)    | LLVM IR                           | LLVM IR (instcombine)     |
| Largeurs              | 8/16/32/64/128                    | via types LLVM                    | mots iN                   |
| Recherche             | E-graph + Rust ∥ SMT CEGIS        | E-graph + énumérative             | énumération SMT           |
| Solveur               | Bitwuzla (QF_BV)                  | Z3                                | SMT (Z3)                  |
| Certificat final      | Lean 4 `bv_decide` + audit axiomes | vérifications fixpoint Alive2    | aucun (par instruction)   |
| Opérations SIMD       | `vadd32`, `lut3`, propositions SWAR | —                               | —                         |
| Flags conditionnels   | hypothèses `nsw`/`nuw`/`exact`    | via Alive2                        | nsw/nuw                   |
| Interface             | CLI + menu interactif (EN/FR)     | pass + toolkit                    | pass + outil              |

## Atouts clés

- **Certificat de bout en bout** : un candidat n'est rapporté qu'après que
  Lean 4 `bv_decide` a prouvé l'équivalence pour TOUTES les entrées de la
  largeur, avec un audit explicite `#print axioms` en liste blanche.
- **Statuts honnêtes** : `PROVED`, `CANDIDATE`, `FAILED`,
  `PROVED_OPTIMAL_IN_SPACE`, … — la minimalité n'est jamais revendiquée en
  général ; `--prove-optimal` scopé à l'espace exploré uniquement.
- **Multi-largeur par construction** : le même pipeline couvre les mots de
  8 à 128 bits, y compris les opérations large SIMD 128.
- **Échecs actionnables** : chaque exécution `FAILED` s'accompagne d'un
  code de diagnostic et d'une commande concrète au lieu d'une erreur nue.
- **Interface bilingue** : sélection EN/FR au démarrage (`--lang`, option
  `L` du menu, téléchargement à la demande d'un seul fichier
  `locales/<lang>/strings.json`) ; les statuts machine, les clés JSON et
  le code Lean ne sont jamais traduits.

## Feuille de route

- v25.0.0-alpha.1 (actuelle, « Next-Gen Verified Superoptimizer ») :
  division et modulo entiers par constante via les nombres magiques exacts
  de Granlund–Montgomery — nouveaux opérateurs IR `udiv`/`urem`/`mulhu`
  (coûts 20/20/5) dans ir/smt/emitcode/frontends, nouvel étage `const_div`
  avec une condition de validité O(1) rigoureusement dérivée (théorème
  d'exactitude à deux résidus, validé exhaustivement en w=8 et largement
  échantillonné en 16/32/64) couvrant le schéma « simple » ET le schéma
  « increment », plus les puissances de 2 sur 8–128 bits ; extraction
  e-graph exacte par coût DAG (`extract_dag_exact`, branch-and-bound avec
  repli glouton) ; `--bench-vs-llvm` gain matériel avant/après via llvm-mca
  (fail-soft) ; optimiseur de crates Rust `cargo-aegis` (CARGO_TARGET_DIR
  isolé, certificat Lean, émission Rust optionnelle) ; GitHub Action
  réutilisable officielle (`action.yml`) ; playground web temps réel
  (`app.py`, 100 % stdlib, localhost uniquement, presets + C99/Rust/Lean
  côte à côte). Correctifs v24.1.1 inclus : relance boost sur épuisement
  du solveur, `SmtWatchdog._kill` propre, et `--rewrite-ir` n'écrase plus
  `--scan-file` quand les chemins diffèrent.
- v24.1.0 (Solid Gold Edition) : correctifs critiques issus des benchmarks
  Colab — les preuves Lean 4 sur DAG partagé émettent désormais des
  `let`-bindings au lieu de substitutions dupliquées exponentiellement (temps
  `bv_decide` de `mul_315` ramené de ~71 s à quelques secondes), collision de
  noms de registres SSA corrigée lors de la fusion SLP de deux pointeurs
  distincts (`--vectorize-mem` réécrit maintenant des fichiers `.ll`
  entiers, `define void` inclus), et chemin rapide de preuve `logic` étendu
  de 128 à 256/512 bits (contrôle différentiel puis Lean `bv_decide`
  direct, sans la lenteur de Bitwuzla aux grandes largeurs). Déblocage
  RAM/CPU : `SEEN_BITS_MAX` porté de 22 à 30 dans le moteur Rust
  (`AtomicSeenTable` jusqu'à 1 milliard de slots ≈ 8 Go), taille de la table
  `seen` bornée par le budget de nœuds, et `--retry-noseen` autorisé à gros
  budget de nœuds. Nouveaux profils de puissance matérielle :
  `--profile {eco,balanced,max,extreme}` avec surcharges
  `--max-ram-mb/--node-budget/--smt-budget` (détection matérielle sans
  dépendance, télémétrie traduite). Mine d'or formelle Lean 4 optionnelle :
  `--lean-db` (strictement opt-in, désactivé par défaut) propose des
  identités BitVec canoniques issues de la stdlib Lean 4 / `lean-mlir` /
  *Hacker's Delight* — les candidats ne sont jamais crus : ils sont
  intégralement re-vérifiés par la chaîne d'oracles ; `--sync-lean-db`
  importe des packs JSON externes à la demande.
- v24.0.0 : classement par coût matériel réel via `llvm-mca`
  (`--mca-cpu`, fail-soft), largeurs vectorielles 256 (AVX2) et 512
  (AVX-512) prouvées par Lean 4 `BitVec 256/512` avant toute émission
  d'intrinsics (fail-closed), coalescing mémoire SLP scalaire→`<4 x i32>`
  (`--vectorize-mem`, noyau certifié Lean 4), `const_mul` récursif dans la
  saturation de l'e-graph (expressions composées comme `(x*45)+(y*73)`),
  moteur Rust multi-thread (`--threads`), banque de contre-exemples Lean
  (`cex_bank.json`), preuve multi-largeur en lot (`--prove-all-widths`),
  redirection dynamique de compatibilité `v13.*` (22 shims statiques
  supprimés).
- v23.0.0 : réécriture IR in-place certifiée (`--rewrite-ir`),
  cache persistant des chaînes `const_mul`, preuve rapide 128-bit `logic`
  (contrôle différentiel puis Lean `bv_decide` directement), prune rapide
  du moteur Rust multi-largeur, gestion corrigée des feuilles constantes
  `lut3`.
- v22.2.0 : correctifs critiques issus des benchmarks (arbres
  `lut3` multi-instructions, encodage de localisation SMT à `m=2`),
  `--fast` par défaut dans l'UI, diagnostiqueur d'échec actionnable,
  encadré bilingue aligné.
- Ensuite : protocole de benchmark comparatif à entrées/budgets identiques
  vs Souper/Minotaur, CEGIS adaptatif avec banque de contre-exemples,
  intégration d'un vérificateur de certificats LRAT, couverture du lifting
  SIMD.

## Installation

```bash
pip install -e .            # package aegis_bv + points d'entrée
aegis-bv --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
aegis-menu
```

Langue : `aegis-bv --lang fr` (ou `--lang en`) ; le menu interactif demande
une seule fois (`1` English / `2` Français), mémorise le choix dans
`~/.aegis_lang` et ne télécharge à la demande que le fichier
`locales/<lang>/strings.json` de la langue choisie.

## Utilisation

```bash
aegis-bv --expr "(x ^ y) & 1" --consts 0,1
aegis-bv --spec spec.txt --width 32 --max-cost 5
aegis-bv --ll input.ll --ll-flags
aegis-bv --expr "(x * 5) & 0xF" --consts 0,1 --free-consts 1 --width 64
aegis-bv --expr "(x + x) & 0xFF" --width 128 --prove-optimal
aegis-bv --scan-file input.ll --rewrite-ir input.opt.ll
aegis-bv --expr "(x * 45) + (y * 73)" --consts 0,1,45,73 --width 64
aegis-bv --expr "(x & 1) | ((x >> 1) & 1)" --width 256 --emit-simd-c out.c
aegis-bv --scan-file input.ll --rewrite-ir input.opt.ll --vectorize-mem
aegis-bv --expr "(x * 73)" --consts 0,1,73 --mca-cpu native
aegis-bv --expr "(x * 45)" --consts 0,1,45 --prove-all-widths --threads 4
aegis-bv --expr "(x * 315)" --consts 0,1,315 --profile extreme
aegis-bv --expr "(x + x) & 0xFF" --width 512 --profile max --max-ram-mb 2048
aegis-bv --expr "(x ^ y) & 1" --consts 0,1 --lean-db
aegis-bv --sync-lean-db lean_bitvec_db.json
```

**Le mode rapide est le défaut** : la CLI lance `--fast` sauf si
`--exhaustive` est passé. Le mode rapide arrête Rust/SMT dès qu'un gain
strict est trouvé à l'étage 0 (la chaîne de preuve est inchangée — le gain
reste intégralement re-prouvé). Passez `--exhaustive` pour forcer la
recherche complète (Rust ∥ Bitwuzla même après un gain d'étage 0).
`--fast` reste accepté pour rétrocompatibilité et est mutuellement exclusif
de `--exhaustive`.

**Profils de puissance matérielle (v24.1.0)** : `--profile
{eco,balanced,max,extreme}` (défaut `balanced`) dimensionne threads, plafond
RAM, budget de nœuds, budget SMT et table `seen` du moteur Rust à partir
d'une détection matérielle sans dépendance (`os.cpu_count()` +
`/proc/meminfo`). `extreme` active en plus `AEGIS_KB`,
`AEGIS_ENGINE_MULTIWIDTH` et `AEGIS_SIMD_SYNTH`. Affinez n'importe quel
profil avec `--max-ram-mb <Mo>` (budget de nœuds recalculé
proportionnellement), `--node-budget` et `--smt-budget` ; une ligne de
télémétrie matérielle traduite est affichée avant chaque optimisation.

**Mine d'or Lean 4 optionnelle (`--lean-db`, v24.1.0)** : strictement
opt-in (désactivée par défaut, ou `AEGIS_LEAN_DB=1`). Elle ne fait que
*proposer* des identités BitVec canoniques (avg_floor/avg_ceil, byte swaps,
min/max signés/non signés, abs, De Morgan, smears, réductions de
masques/décalages — issus de la stdlib Lean 4, `lean-mlir` et *Hacker's
Delight*) appariées par empreintes canoniques O(1), et seulement si la spec
coûte au moins 4. Une proposition n'est jamais crue : elle traverse la
chaîne fail-closed complète (contrôle différentiel + Bitwuzla + Lean 4
`bv_decide` + `#print axioms`). Étendez le catalogue avec
`--sync-lean-db <pack.json>` (import dans `~/.cache/aegis-bv/`, ou
`AEGIS_LEAN_DB_PATH`).

Options utiles : `--consts` (pool de constantes), `--free-consts K`
(autorise K constantes libres SMT — débloque les specs à nombres magiques),
`--sketch` (verrouille le candidat e-graph comme esquisse SMT),
`--demanded` (demande known-bits, n'affaiblit jamais la preuve),
`--emit-c/--emit-rust/--emit-simd-c/--emit-simd-rust` (exports fail-closed),
`--json` (sortie lisible par machine, inclut le dict `diagnosis` en échec),
`--lang {en,fr}`.

**Réécriture IR in-place certifiée (`--rewrite-ir CHEMIN`, avec
`--scan-file`)** : après un scan réussi et la certification Lean 4
(`bv_decide`) `OK` de chaque bloc prouvé, le fichier `.ll` est réécrit avec
les instructions SSA optimisées — noms de registres LLVM et reste du fichier
conservés. Fail-closed : tout bloc non prouvé (ou dont le réassemblage ne
peut être rendu avec certitude) reste strictement inchangé, et l'écriture
est atomique.

**Cache persistant `const_mul`** : les chaînes de multiplication par
constante (remplacement de `x * C` par des séquences shift/add/sub) sont
mémorisées dans `const_mul_cache.json` dans le dossier de cache Aegis
(respecte `AEGIS_CACHE`). Les constantes déjà vues (45, 73, 105, 315, ...)
se résolvent en moins de 0,1 ms aux exécutions suivantes au lieu de relancer
le BFS. Le cache est un pur accélérateur : chaque chaîne rejouée reste
intégralement re-vérifiée par les oracles Bitwuzla + Lean 4.

**`const_mul` récursif dans l'e-graph** : pendant la saturation, tout
e-nœud `mul(x, c)` avec une constante `c > 1` non puissance de deux est
unionné avec la chaîne shift/add/sub correspondante (étapes indexées par
valeur, cache persistant), ce qui permet de réduire dès l'étage 0 des
expressions composées comme `(x * 45) + (y * 73)`. Les chaînes rejouées
suivent la chaîne d'oracles standard ; rien n'est unionné sans construction
rejouable.

**Classement par coût matériel réel (`--mca-cpu CPU`)** : l'IR candidat est
compilé en LLVM IR minimal et mesuré avec `llvm-mca -mcpu=<cpu>`
(`native` supporté via `llc`/`uname`, timeout 5 s) ; la clé de classement
est `(block_rthroughput, total_cycles, coût abstrait)`. Fail-soft : si
`llvm-mca` est absent ou erreur, le modèle de coût abstrait est utilisé et
rien d'autre ne change. La chaîne d'oracles (Bitwuzla + Lean 4) reste
intacte.

**SIMD large 256/512 (fail-closed)** : les largeurs 256 et 512 sont
supportées de bout en bout (E-graph, synthèse `lut3`, Bitwuzla, Lean 4
`BitVec 256/512`, émission d'intrinsics AVX2/AVX-512). Les intrinsics ne
sont émis qu'après succès de la preuve Lean 4 à cette largeur exacte.

**Coalescing mémoire SLP (`--vectorize-mem`, avec
`--scan-file`/`--rewrite-ir`)** : quatre opérations scalaires `i32`
contiguës sur un même pointeur de base sont fusionnées en une opération
vectorielle `<4 x i32>` (`add`/`sub`/`xor`), le noyau packé étant certifié
par un théorème Lean 4 dédié. Fail-closed : tout doute non prouvable sur
l'aliasing, l'ordre ou l'alignement refuse la fusion.

**Moteur Rust multi-thread (`--threads N`, env `AEGIS_ENGINE_THREADS`)** :
partition parallèle lock-free de la profondeur 0 avec table de dédup
partagée `AtomicSeenTable` pour les moteurs u8/u16/u32/u128 (défaut :
jusqu'à 8 workers, plafonné à 16). Seule la recherche de candidats est
parallélisée — chaque candidat reste intégralement re-prouvé par la chaîne
d'oracles Python.

**Banque de contre-exemples Lean** : quand le juge Lean rend `CEX`, le
contre-exemple est enregistré dans `cex_bank.json` et réutilisé par les
recherches SMT ultérieures (persistant, FIFO borné, fail-soft).

**Preuve multi-largeur en lot (`--prove-all-widths`)** : après une
optimisation scalaire prouvée, la règle est en plus prouvée aux largeurs
8/16/32/64 et enregistrée dans `learned_rules.json` avec les seules
largeurs réellement prouvées OK (fail-closed — aucune revendication
d'universalité).
intégralement re-vérifiée par les oracles Bitwuzla + Lean 4.

## Test rapide — UNE commande (Colab)

```python
!curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py
```

## Codes retour

| Code | Signification                                                        |
|------|----------------------------------------------------------------------|
| 0    | artefact écrit et revérifié                                          |
| 2    | échec — ne prouve PAS l'optimalité ; un dict `diagnosis` est rapporté |
| 3    | incohérence de coût                                                  |
| 4    | re-vérification Lean échouée                                         |

## Références

- [google/souper](https://github.com/google/souper) — superoptimiseur pour
  LLVM IR.
- [minotaur-toolkit/minotaur](https://github.com/minotaur-toolkit/minotaur) —
  superoptimiseur à e-graphes.
- [AliveToolkit/alive2](https://github.com/AliveToolkit/alive2) — validation
  automatique de traduction pour LLVM.
- [bitwuzla/bitwuzla](https://github.com/bitwuzla/bitwuzla) — solveur SMT
  pour bit-vectors de taille fixe.
- [egg-tng/egg](https://github.com/egg-tng/egg) — e-graphes / égalité
  saturée.
- [lean-lang/lean4](https://github.com/lean-lang/lean4) — l'assistant de
  preuve Lean 4 (`bv_decide`).

Voir [`aegis_bv/README.md`](aegis_bv/README.md) pour l'architecture complète.
