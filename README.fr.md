# Aegis-bv

[English](README.md) | [Français](README.fr.md) — version française

[![CI](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml/badge.svg)](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)
[![PyPI](https://img.shields.io/pypi/v/aegis-bv)](https://pypi.org/project/aegis-bv/)

Aegis-bv est un superoptimiseur BitVec **léger** multi-largeur
(8/16/32/64/128 bits) pour l'IR LLVM et le code bitvector sur x86-64,
ARM64 et RISC-V, certifié Lean 4. Étant donné une spécification, le
pipeline CEGIS (e-graph, saturation d'égalité) **découvre from scratch**
un programme équivalent moins cher et **certifie** l'équivalence par
vérification formelle : Lean 4 v4.28.0, `bv_decide` natif + audit
`#print axioms` en liste blanche. Zéro Mathlib, zéro `sorry`.

> **Statut : pré-alpha (`0.6.8`).** L'API, la CLI et les formats de sortie
> sont encore instables et peuvent changer à tout moment. Tout résultat
> `PROVED` est une preuve Lean 4 complète — mais attendez-vous à des
> aspérités, et figez la version exacte si vous en dépendez.

## Aegis-bv 0.6.8 — Finalisation certifiée et mesures réelles

### Nouveautés

- **Import XML réel d'uops.info et extraction consciente des ports.**
  `uops_info.py` lit latence, débit, uops, ports et opérandes en distinguant les
  mesures matérielles des données IACA. `--uarch-xml` est disponible dans la
  CLI et `opt-aegis`; un fichier absent ou invalide produit `UNAVAILABLE`.
  Le kernel `--uarch-extract` applique une heuristique déterministe de
  congestion des ports avec des coûts entiers mis à l'échelle, validée par un
  test différentiel Python/Rust.
- **Sous-ensemble IEEE-754 certifié.** `llvm.fabs`, `fneg` unaire et
  `llvm.copysign` sont abaissés en bitcasts et masques pour binary16/32/64,
  avec des preuves Lean `bv_decide` génériques sur `sign/exp/mant`. Les cas
  constants normaux `fadd`/`fmul` binary16/binary32 à résultat exact sont
  également certifiés. Les constantes décimales doivent être exactement
  représentables dans le format cible ; les flags non supportés et les formes
  décimales non exactes sont refusés. Le front-end IEEE-754 général reste
  `PARTIAL`.
- **Boucles mémoire bornées `noalias`.** Les boucles à borne constante gardée
  de 4 à 16 itérations sur éléments 8/32 bits peuvent être déroulées avec un
  certificat Lean d'état final du buffer. Les indices constants permettent le
  forwarding store→load inter-itérations existant. Les bornes dynamiques et
  les alias inconnus sont refusés.
- **Harnais de corpus reproductible.** `benchmarks/corpus_suite.py` rapporte la
  couverture du frontend, les preuves Lean réellement obtenues et les
  régressions de coût. Les gains en nanosecondes ne sont calculés que si les
  JSON baseline et candidate d'`aegis_bench` sont tous deux fournis.

### Vérification

- **1415 tests exécutés — OK (4 skips)** avec Lean 4.28.0 et Bitwuzla 0.11.1.
- Validation du XML réel uops.info, extraction Python/Rust consciente des ports
  et comparaisons JSON aegis_bench.
- Les certificats IEEE-754 et mémoire bornée sont vérifiés par Lean avec
  `#print axioms`; aucune preuve IEEE générale ou CRC32/xxHash n'est revendiquée.

## Aegis-bv 0.6.7 — Mémoire symbolique, référence IEEE-754 et SIMD

### Nouveautés

- **Forwarding mémoire symbolique.** `mem_sym.py` forward un store et élimine
  une lecture redondante lorsque deux GEP ont la même base, le même indice SSA
  typé, le même type et les mêmes flags. Les indices différents, les types
  incompatibles et les candidats inter-blocs restent conservativement refusés.
- **Fusion AC au rebuild.** `EGraph._merge_ac_classes` unionise les classes AC
  déjà présentes lorsque la normalisation rend leurs signatures identiques, avec
  garde anti-cycle et test de non-régression dédié.
- **Noyau de référence IEEE-754 étendu.** `ieee754.py` ajoute `sub`, `div`,
  `sqrt` et `hypot` exacts pour binary32/binary64, avec un arrondi unique au pair le plus
  proche, les sous-normaux, zéros signés, infinis et NaN. Il s'agit d'un noyau de
  référence, pas encore d'un front-end IR certifié Lean.
- **Permutations SIMD canonicalisées.** Les bits de remplissage de `vperm32` sont
  normalisés dans une implémentation partagée par les émetteurs C/Rust. Les 256
  masques 128 bits sont testés exhaustivement, avec des samples lane-crossing
  256/512 et les intrinsèques natifs correspondants.
- **Roadmap 0.6.7.** `docs/ROADMAP-0.6.7.md` distingue le travail livré des
  horizons `PLANNED` : mémoire mutable complète, front-end Lean IEEE-754,
  shuffles à deux sources, Gröbner/LRAT et backends natifs certifiés ne sont pas
  présentés comme livrés.

### PyPI

```bash
pip install aegis-bv==0.6.7
```

### Vérification

- 1385 tests exécutés — **OK (62 skips dépendants de l’environnement)**.
- Les tests mémoire couvrent indices identiques/différents, types et flags
  incompatibles, et refus inter-blocs.
- Les tests IEEE-754 couvrent valeurs spéciales, sous-normaux, points milieu et
  échantillons différentiels aléatoires.
- Les tests SIMD couvrent tous les masques 128 bits et des masques 256/512
  représentatifs.
- Les validations Lean 4 et Bitwuzla restent requises en CI.

Toutes les transformations restent des générateurs revérifiés contre la
spécification originale. Lean 4, le TCB et la chaîne de preuve/oracles ne sont
pas affaiblis.

## Aegis-bv 0.6.6 — Performance certifiée du cœur

### Nouveautés

- **Hash-consing AC.** Les e-nœuds associatifs/commutatifs partagent des classes
  sans changer leur représentation IR binaire. Sur la mesure ciblée de six
  permutations, le graphe passe de 10 à 8 classes et tous les termes partagent
  une racine ; c’est une mesure locale, pas une promesse universelle de 10×.
- **Preuves Kernighan 64 bits par octets.** La boucle popcount utilise huit
  tranches d’octets isolées, un levage 8→64 bits prouvé et un assemblage
  `toNat + omega`, au lieu du certificat SAT 64 bits monolithique qui expire.
  Le certificat complet est accepté par Lean 4.28.0 avec la liste d’axiomes existante.
- **Recherche et cache fail-closed.** La coupe LSB est limitée aux états finaux,
  et le mémo Lean est actif par défaut sauf en mode TCB strict. L’extracteur Rust
  accepte aussi un worker persistant avec framing, avec repli subprocess puis Python
  (`AEGIS_RUST_SERVER=0` désactive le worker).
- **Fusion micro-architecturale contextuelle.** `--uarch-extract` valorise un motif
  `shl 1/2/3 + add` à usage unique comme heuristique LEA/shNadd/add-lsl fusionnée ;
  les usages multiples et les autres montants conservent des coûts séparés.
- **Métadonnées cohérentes.** Paquet, CLI, README, changelog et tests de release
  sont alignés sur `0.6.6`.

### PyPI

```bash
pip install aegis-bv==0.6.6
```

### Vérification

- 1369 tests passent localement, avec 62 skips dépendants de l’environnement.
- Le certificat Kernighan 64 bits est vérifié avec Lean 4.28.0.
- L’extraction Rust est comparée à la référence Python, y compris le worker
  persistant et le mode uarch. Les validations Lean 4 et Bitwuzla restent
  requises en CI.

Toutes les transformations restent des générateurs revérifiés contre la
spécification originale. Lean 4, le TCB et la chaîne de preuve/oracles ne sont
pas affaiblis.

## Aegis-bv 0.6.4 — Pivot architectural unifié

### Nouveautés

- **Réduction polynomiale et arithmétique.** Normalisation modulaire de Horner,
  factorisation des coefficients égaux et chaînage `poly → constmul` réduisent
  les calculs denses avant SMT/Lean. Les multiplications par constante deviennent
  des shifts lorsque cela apporte un gain strict de coût.
- **Levage mémoire.** Les loads `noalias` en lecture seule avec indices GEP
  constants ou symboliques typés deviennent des entrées fraîches typées. L’aliasing
  est limité au même bloc et au même type de load ; les loads LLVM d’origine sont
  conservés.
- **Routage des preuves multi-entrées.** Les bornes `hlt`…`hlt6` couvrent les
  signatures de 1 à 6 entrées. Les candidats polynomiaux linéaires utilisent
  `toNat + omega`, y compris en certification par lot ; les cas non linéaires ou
  bit-à-bit non supportés restent fail-closed.
- **Extraction micro-architecturale optionnelle.** `egraph_extract.rs
  --uarch-extract` peut utiliser les latences approximatives de `uarch_twin`
  comme heuristique. Lean 4 reste le seul juge final.
- **Métadonnées de release cohérentes.** Le paquet, `pyproject.toml`, les README,
  le changelog et les tests de release sont alignés sur `0.6.4`.

### PyPI

```bash
pip install aegis-bv==0.6.4
```

### Vérification

- 1332 tests passent localement, avec 61 skips dépendants de l’environnement.
- Les verdicts dorés sont conformes.
- Les validations d’intégration Lean 4 et Bitwuzla restent requises en CI.

Toutes les transformations restent des générateurs revérifiés contre la
spécification originale. Lean 4, le TCB et la chaîne de preuve/oracles ne sont
pas affaiblis.

## Aegis-bv 0.6.3 — workflows communauté et intégrations fail-soft

- **Workflows source.** `--emit-patch` produit un patch Git unified diff depuis
  une fonction C/Rust pure prouvée ; `--suggest-assumes` transforme les CEX en
  hypothèses conditionnelles C/Rust/LLVM ; `--audit-rewrite` compare deux
  implémentations pures et retourne soit un résultat formel, soit un
  contre-exemple exact.
- **Recherche chirurgicale.** `--hot-only` filtre les fonctions C/Rust/LLVM
  marquées hot ; `--smt-portfolio` lance une course Kissat/CaDiCaL multi-graines
  configurable avec repli Bitwuzla ; `--ai-propose` n'accepte que les propositions
  d'un modèle local explicitement configuré (`AEGIS_AI_COMMAND`) et les conserve
  `UNPROVED` jusqu'à la certification normale.
- **Règles officielles et exports compilateur.** `--sync-lean-db official`
  accepte un pack local désigné par `AEGIS_OFFICIAL_DB_PATH`, mais uniquement
  les entrées portant `LEAN_OK` et une empreinte de preuve.
  `--export-compiler-rule` exporte des templates InstCombine/ISLE depuis les
  règles prouvées pour revue humaine.
- **Workflows développeurs.** `aegis-watch` surveille localement les sources
  C/Rust/LLVM/WAT ; `--deobfuscate-mba` réduit les motifs MBA supportés ; le
  frontend WAT accepte le sous-ensemble SIMD128 certifié (`i32x4.add/sub`,
  opérations bit à bit `v128` et `i8x16.swizzle`) ; `--energy-report` expose
  des estimations analytiques en pJ et `--emit-edge-tests` écrit des tests
  C/Rust uniquement après une preuve Lean.
- Les modèles externes, packs officiels et solveurs sont optionnels. Une
  dépendance absente produit un diagnostic `UNAVAILABLE` explicite ; aucun
  artefact ou certificat non prouvé n'est inventé.
- **Performance sans affaiblir les preuves.** Le moteur Rust et le frontend
  conservent `-O3` avec LTO fat, les binaires natifs sont strippés, les variantes
  IR ne différant que par un champ immédiat inutilisé ne sont prouvées qu’une
  fois, et le menu Colab s’initialise une seule fois.
- **Métadonnées de version cohérentes.** `--version` et les rapports JSON des
  benchmarks lisent la version du paquet dans `aegis_bv/_version.py`, y compris
  lors de l’exécution directe du script.

Pour les adaptateurs optionnels, définir `AEGIS_AI_COMMAND` vers une commande
locale produisant du JSON, `AEGIS_OFFICIAL_DB_PATH` vers un pack validé, et
`AEGIS_KISSAT_CMD` / `AEGIS_CADICAL_CMD` vers les commandes de solveurs
(`{seed}` est substitué lorsqu'il est présent). Les patchs source acceptent
actuellement les fonctions à expression avec paramètres entiers à largeur
fixe ; les formes non supportées sont refusées.

## Aegis-bv 0.6.2 — Toolchain vérifiée, mémo Lean audité et CLI CI

- **Empreinte toolchain et sel de cache.** `toolchain.py` enregistre les
  versions du projet, de Python, Lean, Bitwuzla, Rust et Clang, et sale les
  clés de cache de verdict avec les outils qui participent à la preuve. Un
  changement de Lean ou de Bitwuzla provoque un cache MISS, jamais un trust ;
  `--self-test` signale honnêtement les outils absents.
- **Mémo Lean audité et courses plus rapides.** `AEGIS_LEAN_MEMO=1` ne rejoue
  que les preuves Lean réellement `OK` (jamais CEX/FAIL/timeout), est désactivé
  sous `--strict-tcb` et trace `memo_replay`. Les courses Rust ∥ SMT s'arrêtent
  dès que `best_known <= lower_bound` ; `AEGIS_PERF_TRACE=1` active les spans
  de temps.
- **CLI adaptée à la CI.** `--require {proved,candidate,any}` filtre les codes
  de sortie : un candidat peut être accepté sans écrire d'artefact non prouvé,
  tandis que les erreurs d'intégrité et d'export restent des échecs. Les
  rapports JSON incluent l'empreinte `toolchain`. La compilation Rust rapide,
  le nettoyage des processus et la fixture golden `feistel1` sont aussi mis à
  jour.

## Aegis-bv 0.6.1 — Généralisation du frontend & synthèse sur code réel

Roadmap 0.6.1 :

- **P0 — Compatibilité Clang/LLVM réel.** Les labels numériques
  anonymes (`4:`, `6:`, `8:`) générés par Clang 18+ à `-O0` + mem2reg
  sont reconnus par `lift_diamonds` et levés en `select` sans
  branchement. Les intrinsèques `llvm.cttz` / `llvm.ctlz` sont abaissés
  en IR pur (recherche dichotomique + `select`, largeurs
  8/16/32/64) — essentiel pour la compression, les bitmaps et le
  hachage. Les kernels Rust parser/extract sont **ON par défaut**
  (fallback fail-soft vers Python ; désactiver avec
  `AEGIS_RUST_PARSE=0` / `AEGIS_RUST_EXTRACT=0`), ~2× plus rapide sur
  les gros `.ll`.
- **P1 — Boucles dynamiques et certification de codecs.**
  `--extract-loop-bodies` extrait et optimise les segments de calcul
  pur à l'intérieur des boucles à borne dynamique (via l'AST), en
  conservant le contrôle de flux — les fonctions à boucles ne sont
  plus rejetées. `--prove-inverse ENCODE DECODE` soumet deux fonctions
  LLVM IR mono-blocs SSA pures (unaire, largeurs 8/16/32/64) et génère
  automatiquement le théorème `decode (encode x) = x` vérifié par
  `bv_decide` dans Lean 4, garantissant des codecs lossless,
  sérialisation et bit-packing (composition DAG SSA générale ;
  fail-closed : multi-bloc, mémoire, appels ou formes non supportées
  refusés explicitement).
- **P2 — Synthèse arithmétique et vectorisation avancée.** Instructions
  BMI2 (`pext`/`pdep`/`bzhi`) ajoutées à l'IR scalaire avec sémantique
  d'évaluation de référence, coûts matériel et lowering
  micro-architectural x86 (fail-closed ailleurs). Coalescing mémoire :
  nouvelle forme `(64, 2)` → `<2 x i64>` (align 8), et `align 1`
  autorisé lorsque le pointeur de base porte `noalias`. La propagation
  récursive de `const_mul` est en place via `_union_const_mul_chain`
  dans `egraph.py`.

Appuie sur la 0.6.0 en portant les deux goulots Python mesurés vers des
kernels Rust (désormais **ON par défaut**, fallback fail-soft vers la
référence Python — la TCB et le juge Lean 4 sont inchangés) :

- **`ll_parser.rs` — parser LLVM IR Rust in-process (P0).** Fusion du
  lexer et du parseur récursif en un seul binaire Rust ; les types sont
  internés dans une table JSON `types` unique (références par index) et
  les clés JSON sont raccourcies, ce qui réduit le payload. Mesuré sur
  fixture 673 Ko : **×1.9 bout-en-bout** (−47 % de temps), **×5.7** pour
  le kernel pur. Branché dans `ll_ast.py` derrière `AEGIS_RUST_PARSE=1`
  (seuil 4096 octets, hydratation JSON→dataclasses avec fallback).
- **`egraph_extract.rs` — extraction e-graph DAG-aware en Rust (P1).**
  Port fidèle de l'algorithme Python optimisé (bornes Dijkstra +
  solve mémoïsé à coûts exacts), kernel à vecteurs plats. Seuil
  d'activation mesuré à 256 classes (`AEGIS_RUST_EXTRACT=1`) : en dessous
  Python est plus rapide bout-en-bout (subprocess fixe ~5 ms) ; au-dessus,
  sur les gros e-graphs saturés où Python explose, Rust prend le relais.
- **Durcissement (P3).** Source unique de version `_version.py` (`0.6.1`) ;
  playground POST limité à 64 Ko (HTTP 413) et optimisation protégée par
  un sémaphore (HTTP 429) ; détection RAM Windows via
  `GlobalMemoryStatusEx` ; kernels Rust ajoutés au wheel PyPI et vérifiés
  dans le workflow de publication.
- **CI.** Sous qemu-user (`AEGIS_EMULATED=1`, job riscv64), les kernels
  Rust ne sont **pas compilés** à la volée (rustc émulé trop lent) — repli
  fail-soft sur la référence Python ; le trigger `push` du workflow est
  restreint à `main` pour éliminer le doublon de runs push +
  pull_request en parallèle sur une PR (contention CPU qemu).

## Aegis-bv 0.6.0 — Superoptimiseur vérifié Omega

Aegis-bv est un écosystème superoptimiseur vérifié 1-clic :
division/modulo par constante via les nombres magiques de
Granlund–Montgomery (`udiv`/`urem` coût 20 → 6–15, largeurs 8/16/32/64 +
pow2 jusqu'à 128), extraction e-graph DAG-aware bornée
(branch-and-bound), benchmark matériel avant/après (`--bench-vs-llvm` via
llvm-mca), optimiseur natif de crates Rust (`cargo-aegis`), GitHub Action
réutilisable, playground web temps réel, abaissage fidèle des largeurs
étroites (i8/i16/i32 prouvés dans l'IR 64 bits), banc ouvert en Rust
`std` pur, et un job CI qui prouve le corpus C du dépôt compilé par le
vrai clang du runner — tout est fail-closed, tout est certifié Lean 4.

**Sur PyPI** (`0.6.7`) : [`pip install aegis-bv`](https://pypi.org/project/aegis-bv/) —
zéro dépendance runtime, kernels Rust et locales embarqués dans le wheel ;
chaque release GitHub est publiée sur PyPI automatiquement (Trusted
Publishing, aucun jeton stocké).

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
- **Moteur Rust** (`-O3 + LTO fat + panic=abort`, sans Cargo, `std` pur) :
  évaluation 16 lanes L1 d'abord, coupe registre mort, ordre canonique des
  instructions indépendantes, neutres/absorbants sonores, cancels étendus,
  table de dédup partagée lock-free, moteurs multi-largeur 8/16/32/128,
  chaînes const-mul natives. 0.5.0 : recherche énumérative parallélisée
  par `std::thread::scope` sur les cœurs du profil actif, collecte
  canonique déterministe et propagation immédiate des contre-exemples
  CEGIS à tous les workers.
- **KnownBits ⇄ DemandedBits** (`kb_ext.rs` + `egraph.py`) : propagation
  bidirectionnelle — bits connus à zéro/un de bas en haut, bits demandés de
  haut en bas — éliminant masques redondants et extensions inutiles avant
  la recherche lourde.
- **SMT** : équivalence symbolique Bitwuzla QF_BV, ordre strict des
  constantes magiques libres, watchdog à worker persistant.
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
- **Garde TCB** : chaque preuve Lean est vérifiée sur l'artefact exact,
  avec une allowlist d'axiomes stricte et zéro `sorry` ; un IR malformé est
  refusé avant la preuve. Un garde natif Rust peut accélérer la validation,
  mais toute divergence avec la référence Python désactive ce garde pour les
  performances uniquement, en mode fail-closed ; la vérification n'est jamais
  relâchée.
- **Boucle méta-cognitive Omega** (`--omega-brain`) : générateurs, juge et
  mémoire coopèrent avec des budgets bornés et une chaîne d'intégrité
  SHA-256, avec rapport JSON fail-closed et codes de sortie `0/1/2`.
- **Jumeau micro-architectural** (`--arch`) : classe les candidats déjà
  prouvés pour x86-64, arm64 ou riscv à partir d'estimations scalaires ou
  vectorielles. 0.5.0 : sélection finale par cycles silicium réels — quand
  plusieurs candidats équivalents sont prouvés, le Top-3 est classé par
  `Block RThroughput` et cycles totaux `llvm-mca` (départage analytique,
  fail-soft), pas seulement au nombre d'opcodes IR. Cela ne concerne que le
  classement et ne peut jamais transformer une preuve échouée en succès.
- **Mode compilateur drop-in (`--compile-c`)** : compile un C avec
  `clang -O1 -S -emit-llvm`, extrait et optimise les îlots purs (tables de
  constantes, diamants, petites boucles), certifie chaque réécriture via
  Lean 4 et émet un C optimisé accompagné de son pack Proof-Carrying Code —
  fail-closed : tout îlot non prouvé est émis inchangé.
- **Pliage des tables de constantes** (`ll_ast.py` + `mem_sym.py`) : les
  lectures dans des globales `constant [N x iT]` indexées par une
  expression prouvée in-bounds (Base64, UTF-8, CRC) sont réécrites en
  arbres select purement bit-à-bit, optimisables et certifiables Lean 4.

- **Abaissage fidèle des largeurs étroites (0.5.6/0.5.7)** : les
  opérations `i8`/`i16`/`i32` sont zero-extendues dans l'IR 64 bits puis
  masquées à leur largeur (binops, shifts, icmp non signés, select ;
  paramètres masqués à l'entrée du bloc, constantes réduites à leur
  largeur) ; `ashr iN` passe par une extension de signe exacte et `icmp`
  signé par une extension de signe de chaque opérande — la sortie
  `mul i32` du clang réel est EXTRAITE et PROUVÉE, pas refusée. `i128`
  reste le seul refus de largeur documenté.
- **Extracteur SPEC acyclique** (`benchmarks/spec_extract.py`) :
  classification fail-closed par fonction d'un arbre `.ll` réel généré
  par clang (boucles/mémoire/appels rejetés avec fichier:ligne),
  extraction des blocs purs, `--prove` pipeline complet optionnel,
  déduplication des blocs identiques (un passage pipeline par contenu
  unique, résultat répliqué avec champ `dedup` explicite), `--jobs
  auto`, ciblage `--functions`, `--out-dir`, schéma JSON `aegis_spec/2`,
  sorties CSV/SARIF.
- **Banc ouvert** (`benchmarks/aegis_bench`, Rust `std` pur) : 8 kernels
  du domaine public (type BLAKE3, xxHash, Speck, ChaCha20, CRC32, Base64,
  Lehmer, fmix64) mesurés en temps réel (médiane ± MAD), cross-platform,
  JSON `aegis_bench/1` + Markdown ; compilé et fumé par le job CI
  `bench-rust`, qui prouve aussi le corpus C du dépôt bout en bout
  (job `clang-corpus` : clang → extraction → Lean 4.28.0 + Bitwuzla →
  invariants fail-closed re-vérifiés).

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
- **Intégrité Omega** : `--omega-brain` produit des preuves machine-lisibles
  pour la source, le candidat, le juge et l'audit, tandis que `--arch`
  ajoute un rapport micro-architectural estimatif derrière la chaîne de
  preuves.
- **Coût des preuves Lean par largeur** : le temps de `bv_decide` Lean 4 n'est
  pas encore mesuré systématiquement en CI. À titre indicatif, les preuves
  de 8 à 32 bits vont généralement de moins d'une seconde à plusieurs
  secondes, celles de 64 bits de plusieurs secondes à plusieurs minutes, et
  celles de 128 bits peuvent prendre plusieurs minutes ou atteindre le
  timeout selon la forme de l'expression et la taille du DAG de preuve. Ces
  plages sont non garanties et ne constituent aucun engagement de performance.

## Feuille de route

- 0.6.8 (actuelle) : sous-ensembles IEEE-754 et mémoire bornée certifiés,
  extraction `uops.info` consciente des ports, rapport de corpus reproductible
  et frontières restantes dans [la roadmap](docs/ROADMAP-0.6.8.md) ;
- 0.6.7 : forwarding mémoire symbolique, fusion AC au rebuild, noyaux
  IEEE-754 `sub/div/sqrt/hypot` exacts et permutations SIMD canonicalisées ; les horizons plus larges restent
  `PLANNED` dans [la roadmap](docs/ROADMAP-0.6.7.md) ;
- 0.6.6 : hash-consing AC, preuves Kernighan par octets, extraction
  Rust persistante, coupe LSB finale et fusion uarch contextuelle ; chaque
  candidat reste certifié Lean et fail-closed ;
- 0.6.4 : prétraitement mémoire/polynomial unifié, routage `omega`
  linéaire pour les lots multi-entrées, chaînage `poly → constmul` et extraction
  e-graph micro-architecturale optionnelle ; chaque candidat reste certifié Lean ;
- 0.6.3 : patchs source et hypothèses guidées par CEX, audit de
  réécriture, scan hot-only, validation du pack officiel, portfolio SAT, IA
  locale opt-in, watch local, exports de règles compilateur, désobfuscation
  MBA, sous-ensemble Wasm SIMD128 certifié, rapports énergie et tests aux
  limites ; assets externes fail-soft ;
- 0.6.2 : empreinte toolchain et sel de cache de verdict, mémo
  Lean process-local audité, arrêt précoce des courses Rust/SMT,
  `perf_trace` opt-in, `--self-test`, `--require {proved,candidate,any}`,
  empreintes toolchain dans les JSON, compilation Rust CI plus rapide et
  nettoyage des workers Lean/SMT ; [changelog](CHANGELOG.md) ;
- 0.6.1 : généralisation du frontend & synthèse sur code réel —
  labels numériques anonymes (Clang 18+ `-O0`), abaissement
  `llvm.cttz`/`llvm.ctlz` en IR pur (i8→i64), `--extract-loop-bodies`
  (extraction AST des segments purs dans les boucles dynamiques),
  `--prove-inverse` (théorème Lean 4 `decode(encode(x)) = x` par
  `bv_decide`), instructions BMI2 (`pext`/`pdep`/`bzhi`), coalescing
  mémoire `<2 x i64>` avec `noalias` align 1 ; kernels Rust parser +
  extraction e-graph **ON par défaut** (`AEGIS_RUST_PARSE`/`AEGIS_RUST_EXTRACT`,
  fallback fail-soft vers Python, `×1.9` bout-en-bout sur gros .ll) ;
  perf CI : court-circuit spec optimale (0 s), plafonds specs denses
  SMT/Rust (15 s/60 s), `engine_timeout` par profil, `MAX_INPUTS` 4,
  feedback temps réel, verrou compilation Rust inter-processus —
  **clang-corpus 11 min → 1 min 55 s (÷6)** ; durcissement (source
  unique de version, gardes playground 413/429, détection RAM Windows,
  kernels dans le wheel PyPI) ; [changelog](CHANGELOG.md) ;
- 0.6.0 : chantier Python→Rust, mesuré d'abord — kernel
  `ll_lexer.rs` (première brique du parser LLVM IR Rust ; opt-in
  `AEGIS_RUST_LEX=1`, canary d'équivalence, fallback fail-soft), audit
  code mort (0 module orphelin, vulture propre),
  [roadmap](docs/ROADMAP-0.6.0.md) ;
- 0.5.9 : packaging PyPI — publication automatique depuis les releases GitHub (trusted publishing OIDC, aucun jeton stocké), wheel et sdist complets (kernels Rust + locales embarqués, MANIFEST.in) ;
- 0.5.8 : rapidité et usage ciblé — déduplication des blocs
  identiques dans `spec_extract` (même prog/constantes/arité ⇒ même
  théorème : un seul passage pipeline par contenu unique, résultat
  répliqué avec champ `dedup` explicite — le statut répliqué est celui
  de la preuve réelle, jamais inventé ; `--no-dedup` pour désactiver),
  `--jobs auto` (nb de CPU, plafonné à 8), `--functions f1,f2`
  extraction ciblée, schéma JSON `aegis_spec/2` (`meta.jobs/dedup/
  functions`, `summary.blocks_unique/dedup_saved`), et un job CI
  `clang-corpus` : le corpus C du dépôt est compilé par le VRAI clang
  du runner, prouvé avec Lean 4.28.0 + Bitwuzla, et les invariants
  fail-closed sont re-vérifiés bout en bout.
- 0.5.7 : abaissage fidèle complet des largeurs étroites — les
  opérations `i8`/`i16`/`i32` sont zero-extendues dans l'IR 64 bits puis
  masquées à leur largeur (binops, shifts, icmp non signés, select ;
  paramètres masqués à l'entrée du bloc, constantes masquées à leur
  largeur) : le genre `mul i32` de clang est désormais extrait et prouvé
  au lieu d'être refusé ; `ashr iN` passe par une extension de signe
  exacte et `icmp` signé par une extension de signe de chaque opérande ;
  `i128` reste le seul refus de largeur (dette documentée), classé
  `largeur`. Fuzz IR étendu (ashr + icmp signé contre une référence
  LLVM indépendante), verdicts dorés régénérés ; le banc Rust ouvert
  compile et tourne en fumée dans la CI.
- 0.5.6 : boutons de ressources unifiés sur tous les points d'entrée,
  `spec_extract --jobs N` + `--cache` opt-in, document de feuille de route
  ([docs/ROADMAP-0.5.6.md](docs/ROADMAP-0.5.6.md)).
- 0.5.5 : performance et hygiène — code mort mesuré puis
  retiré (l'encodage SMT de localisation opt-in : +2,4 % de temps
  Bitwuzla, aucun gain de synthèse, supprimé avec son hook et ses
  tests), banc `--jobs N` (pré-calcul pipeline en parallèle via
  ProcessPoolExecutor, engine_threads=1 par worker — N bancs en
  parallèle battent N/2 séquentiels à 2 threads sur petites machines ;
  défaut 1 = séquentiel, inchangé), mode `--cold` du banc (suivi 0.5.4
  documenté), extracteur SPEC acyclique (`benchmarks/spec_extract.py` :
  classification fail-closed par fonction — boucles/mémoire/appels
  rejetés explicitement avec fichier:ligne — extraction des blocs
  purs, option `--prove` pipeline complet, sorties JSON + Markdown
  reproductibles), alignement de version.
- 0.5.4 : correctif fail-closed du reporting [TCB] (le statut
  Lean FAIL d'un candidat refusé ne fuit plus dans une ligne PROVED ;
  le statut audité du candidat prouvé est toujours affiché), décomposition
  complète des prédicats `icmp` dans le frontend (`ne`, `ugt`, `uge`,
  `ule`, `sge`, `sgt`, `sle` abaissés en `eq`/`slt` + `xor 1`, donc
  `if (x != y)` et les comparaisons signées/non signées du clang réel
  sont acceptées), support ARM64 natif (détection CPU via `/proc/cpuinfo`
  mappant Cortex-X4/A720/A520/N2/A78/A76 vers les cibles llvm-mca ;
  alias d'architecture `arm64_cortex_a720`/`a520`/`x4` ; job CI ARM64
  natif lançant la suite cœur ; mesures hôte ARM64 dans
  [docs/arm64.md](docs/arm64.md)), mode `--cold` du banc (vide les
  caches moteur Rust et preuves pour des timings à froid honnêtes),
  alignement de version.
- 0.5.3 : `getelementptr` abaissé en arithmétique d'adresses
  pure dans le frontend scalaire (pointeurs = BitVec 64 ; `inbounds`
  accepté comme choix documenté — les réécritures d'équivalence
  n'ajoutent jamais d'hypothèse d'inbounds) et `br`/`phi` abaissés pour
  les diamants acycliques (phi → select, plusieurs phi simultanés,
  triangles à bras vide, chaînes de diamants ; boucles/back-edges
  rejetées explicitement avec `loop/back-edge not modeled` ; champ
  `cfg=linear|diamond` dans la ligne [TCB] du pipeline), correctif
  conv/freeze après une op binaire (use-before-def), rapidité du banc
  (blocs SMT-hard fmix64 en opt-in), tests dédiés ll_ast/mem_sym,
  documentation de la matrice d'options, alignement de version.
- 0.5.1 : inlining inter-procédural des fonctions pures, SROA
  pile pour les `alloca` non échappés, idiomes de boucles symboliques
  (accumulation linéaire, popcount Kernighan SWAR), SLP large
  (`<8 x i32>`, `<16 x i8>`), réductions horizontales
  (`vhadd32`/`vhxor32`) et masques vectoriels (`vselect32`).
- 0.5.0 : correctifs issus du banc réel (métriques llvm-mca sur
  assembleur natif, encodage SMT SIMD fail-soft, lemmes Lean de division
  par constante restructurés, budgets SMT câblés au profil), recherche
  Rust multi-cœur, pliage des tables de constantes, sélection finale par
  cycles réels, KnownBits/DemandedBits bidirectionnel et mode
  `--compile-c` avec packs Proof-Carrying Code.
- 0.4.x : division/modulo par constante (Granlund–Montgomery, lemmes Lean
  restructurés), casts zext/sext/trunc, forwarding mémoire `noalias`,
  injection des contre-exemples CEGIS, profils de ressources adaptatifs.
- 0.1.0–0.3.0 : extraction e-graph DAG-aware bornée, `--bench-vs-llvm`,
  `cargo-aegis`, GitHub Action réutilisable, playground web, orchestration
  méta-cognitive Omega, gardes TCB.
- Historique complet : voir [CHANGELOG.md](CHANGELOG.md).

## Installation

```bash
pip install aegis-bv        # depuis PyPI — zéro dépendance runtime
aegis-bv --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
aegis-menu

# développement, depuis un clone du dépôt :
pip install -e .            # package aegis_bv + points d'entrée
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
aegis-bv --expr "(x * 45) + (y * 73)" --consts 0,1,45,73 --width 64
aegis-bv --expr "(x & 1) | ((x >> 1) & 1)" --width 256 --emit-simd-c out.c
aegis-bv --scan-file input.ll --rewrite-ir input.opt.ll --vectorize-mem
aegis-bv --expr "(x * 73)" --consts 0,1,73 --mca-cpu native
aegis-bv --expr "(x * 45)" --consts 0,1,45 --prove-all-widths --threads 4
aegis-bv --expr "(x * 315)" --consts 0,1,315 --profile extreme
aegis-bv --expr "(x + x) & 0xFF" --width 512 --profile max --max-ram-mb 2048
aegis-bv --expr "(x ^ y) & 1" --consts 0,1 --lean-db
aegis-bv --sync-lean-db lean_bitvec_db.json
aegis-bv --ll input.ll --arch x86-64
aegis-bv --omega-brain omega_source.ll
aegis-bv --compile-c input.c -o output.c --emit-pcc proofs.json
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

**Boutons de ressources unifiés (0.5.6, étendus 0.5.8)** — le même contrat
de ressources sur tous les points d'entrée (CLI `aegis-bv`,
`benchmarks/spec_extract.py`, action composite) :

| bouton | où | signification |
|---|---|---|
| `--profile {eco,balanced,max,extreme}` | partout (env `AEGIS_PROFILE`) | dimensionne threads / plafond RAM / budgets nœuds & SMT ; ne touche jamais les oracles |
| `--max-ram-mb <Mo>` | `aegis-bv` | écrase le plafond RAM du profil (budget nœuds recalculé) |
| `--node-budget <N>` / `--smt-budget <S>` | `aegis-bv` | budgets de recherche explicites (écrasent le profil) |
| `--timeout <S>` | `aegis-bv --scan-file` | budget par appel Lean (défaut 900 s) |
| `--jobs N` / `--jobs auto` | `benchmarks/run.py`, `spec_extract` | workers de preuve en parallèle (`auto` = nb de CPU, plafonné à 8) ; l'ordre du rapport est préservé |
| `--cache` / `--no-cache` / `--trust-cache` | `aegis-bv`, `spec_extract` | réutilisation du cache de preuves (`trust-cache` réutilise un livrable sans re-certifier Lean — replay local uniquement, jamais en CI) |
| `--functions f1,f2` | `spec_extract` | extrait/prouve seulement ces fonctions — runs itératifs ciblés |
| `--no-dedup` | `spec_extract` | désactive la déduplication des blocs identiques (défaut actif : même prog/constantes/arité ⇒ un seul passage pipeline, résultat répliqué avec champ `dedup` explicite — le statut répliqué est celui de la preuve réelle, jamais inventé) |

**Flux de travail corpus SPEC (`benchmarks/spec_extract.py`, 0.5.8)** —
mesurer honnêtement la fraction d'un arbre `.ll` réel généré par clang que
couvre le frontend, puis prouver chaque bloc pur :

```bash
clang -O0 -Xclang -disable-O0-optnone -S -emit-llvm -o k.ll k.c
opt -passes=mem2reg -S -o k.ll k.ll
python3 benchmarks/spec_extract.py . --prove --jobs auto \
        --out-dir spec_out --format csv sarif
# re-run ciblé sur une seule fonction :
python3 benchmarks/spec_extract.py . --prove --functions kernel --json spec_out/r.json
```

La CI exécute ce chemin bout en bout sur le corpus C du dépôt
(job `clang-corpus`) : compilation par clang → extraction → preuves avec
Lean 4.28.0 + Bitwuzla → re-vérification des invariants fail-closed
(aucun statut inventé, aucune EXCEPTION de pipeline, chaque rejet avec
sa raison explicite).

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
