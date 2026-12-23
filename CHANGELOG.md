# Changelog

Historique des versions. La version courante est documentée dans
[README.md](README.md) / [README.fr.md](README.fr.md).

## 0.6.8 — fondations mesurées et frontières explicites

- **uops.info réel.** Import XML des mesures matérielles, distinction IACA,
  lookup fail-closed par architecture/largeur/forme et transmission du coût
  heuristique à `egraph._uarch_costs`. La saturation des ports et la validation
  silicium restent `PARTIAL`.
- **Harnais de corpus.** `benchmarks/corpus_suite.py` produit des rapports JSON
  et Markdown de couverture, preuves et régressions de coût. Les gains en
  nanosecondes exigent deux JSON aegis_bench baseline/candidate ; aucun gain
  n'est inventé sinon.
- **Limites assumées.** Le front-end IEEE-754 Lean complet et les boucles
  mutable bornées ne sont pas implémentés de bout en bout ; ils restent
  `PARTIAL` dans `docs/ROADMAP-0.6.8.md`. La revue par les pairs et l'adoption
  externe restent `PLANNED`.
- **Métadonnées.** Version alignée sur `0.6.8` ; invariants Lean 4, TCB,
  `#print axioms`, oracles et fail-closed inchangés.
- **Finalisation certifiée IEEE-754 partielle.** Abaissement prouvé de
  `llvm.fabs`, `fneg` unaire et `llvm.copysign` en binary16/32/64, plus les cas
  constants normaux `fadd`/`fmul` binary16/binary32 à résultat exact. Les
  constantes décimales non exactement représentables et les flags non supportés
  sont refusés. Les preuves Lean `bv_decide` et les audits `#print axioms` sont
  effectifs ; le front-end IEEE général reste `PARTIAL`.
- **Boucles mémoire bornées certifiées.** Déroulage de 4 à 16 itérations pour
  le motif canonique `noalias` avec garde de borne, éléments 8/32 bits et certificat
  Lean d'état final. Le forwarding store→load inter-itérations est réutilisé après
  déroulage ; les alias inconnus et bornes dynamiques restent refusés.
- **CLI et extracteur conscient des ports.** `--uarch-xml` dans `cli.py` et
  `opt_aegis.py`, diagnostic `UNAVAILABLE` si absent/invalide, coûts entiers
  partagés et pénalité de congestion des ports dans `egraph_extract.rs`, avec
  test différentiel Python/Rust.
- **Validation complète.** **1415 tests, OK (4 skips)** avec Lean 4.28.0 et
  Bitwuzla 0.11.1 ; verdicts dorés conformes et CLI `Aegis-bv 0.6.8`.

## 0.6.7 — cap ambitieux : mémoire symbolique, IEEE-754 et SIMD

- **Roadmap explicite.** `docs/ROADMAP-0.6.7.md` fixe cinq horizons et marque
  les livrables `IMPLEMENTED`, `PARTIAL` ou `PLANNED`. La mémoire mutable
  complète, le front-end Lean IEEE-754, les shuffles à deux sources, Gröbner/
  LRAT et les backends natifs certifiés ne sont pas revendiqués comme livrés.
- **Forwarding mémoire à indices symboliques.** `mem_sym.py` reconnaît des GEP
  avec le même indice SSA typé, la même base, le même type et les mêmes flags
  pour le store→load forwarding et l’élimination des lectures redondantes.
  Les indices différents, types incompatibles et franchissements de blocs sont
  refusés ; les tests couvrent également les refus de flags.
- **Fusion AC au rebuild.** `EGraph._merge_ac_classes` unionise les classes AC
  déjà présentes dont les signatures deviennent identiques après normalisation,
  avec garde anti-cycle et test de non-régression dédié.
- **IEEE-754 exact étendu.** `ieee754.py` ajoute `sub`, `div`, `sqrt` et `hypot`
  pour binary32/binary64 avec rationnels exacts, arrondi unique au pair le plus
  proche, sous-normaux, zéros signés, infinis et NaN. Les tests couvrent les cas
  spéciaux, les points milieu et des échantillons différentiels Python. Ce noyau
  de référence ne change pas les verdicts et n’est pas encore un front-end Lean.
- **SIMD `vperm32` canonicalisé.** `ir.py` normalise les bits de remplissage des
  masques et `emit_simd.py` réutilise cette canonicalisation dans les constantes
  et les instructions C/Rust. Les 256 masques 128 bits sont testés exhaustivement,
  avec des samples lane-crossing 256/512 et les intrinsèques natifs.
- **Métadonnées.** `_version.py`, `pyproject.toml`, la CLI, les README, le
  changelog et les tests de release sont alignés sur `0.6.7`. Les invariants
  Lean 4, TCB, `#print axioms`, oracles et fail-closed sont inchangés.

## 0.6.6 — performance certifiée du cœur

- **Hash-consing associatif/commutatif.** `EGraph` partage les classes AC équivalentes
  sans changer l’arité binaire des e-nœuds. Mesure ciblée : six permutations de
  trois termes passent de 10 à 8 classes et partagent une racine ; aucun gain
  universel de 10× n’est revendiqué. Les opérations non associatives comme `sub`
  et `mulhu` ne sont pas fusionnées.
- **Kernighan 64 bits par tranches d’octets.** Le certificat monolithique SAT,
  qui expire, est remplacé par un lemme octet `bv_decide` réutilisé huit fois,
  un levage 8→64 bits et un assemblage `toNat + omega`. Le certificat complet est validé avec
  Lean 4.28.0 et la liste d’axiomes existante ; les tests différentiels couvrent
  le nouveau circuit `i64`.
- **Coupe LSB et mémo Lean.** Le rejet sur le bit 0 est limité aux états
  finaux pour ne pas rejeter à tort les états intermédiaires. `AEGIS_LEAN_MEMO`
  est actif par défaut, avec opt-out et désactivation sous `AEGIS_STRICT_TCB=1`.
- **Worker Rust persistant.** `egraph_extract.rs --server` utilise un protocole
  binaire préfixé par la longueur. Le client Python réutilise le processus, borne
  les cadres à 64 Mio et retombe sur le subprocess puis sur l’extracteur Python
  en cas d’incident (`AEGIS_RUST_SERVER=0` désactive le worker).
- **Fusions micro-architecturales.** `--uarch-extract` applique une remise de
  coût contextuelle à `shl 1/2/3 + add` à usage unique, avec opérandes distincts.
  Les usages multiples et les autres montants conservent les coûts séparés ;
  Python et Rust restent différentiels.
- **Métadonnées.** `_version.py`, `pyproject.toml`, CLI, README, changelog et
  tests de release sont alignés sur `0.6.6`. Les invariants Lean 4, TCB,
  `#print axioms` et fail-closed sont inchangés.

## 0.6.4 — pivot architectural unifié

- **Prétraitement amont fail-closed.** Levage des loads `noalias` en lecture
  seule avec indices constants ou symboliques typés, aliasing limité au même
  bloc et au même type, et conservation des loads dans le LLVM source.
- **Polynômes modulaires.** Réduction de Horner, factorisation des coefficients
  égaux et chaînage `poly → constmul` ; les candidats restent comparés à la spec
  originale par les oracles habituels.
- **Preuves multi-entrées.** Génération des bornes `hlt`…`hlt6` et routage des
  expressions linéaires vers `toNat + omega`, y compris dans `certify_batch` ;
  les expressions non linéaires ou non supportées par `omega` ne sont pas
  aiguillées vers ce chemin.
- **Extraction optionnelle.** `egraph_extract.rs --uarch-extract` accepte des
  poids approximatifs de `uarch_twin`, avec repli fail-soft sur le coût
  abstrait. Lean 4 reste le seul juge final.
- **Version et documentation.** Paquet, métadonnées et README alignés sur
  `0.6.4` ; les invariants TCB et `#print axioms` sont inchangés.

## 0.6.3 — workflows communauté et intégrations fail-soft

- **Patchs et diagnostic source.** `--emit-patch` génère un unified diff Git
  depuis une fonction C/Rust pure prouvée, avec commentaire de preuve ;
  `--suggest-assumes` analyse les CEX (fichier ou banque persistante) et
  propose des hypothèses conditionnelles ; `--audit-rewrite` compare deux
  implémentations pures et retourne un certificat ou un CEX exact.
- **Ciblage et recherche.** `--hot-only` filtre les fonctions marquées hot en
  C/Rust/LLVM ; `--smt-portfolio` ajoute une course CNF Kissat/CaDiCaL
  multi-graines configurable avec repli Bitwuzla ; `--ai-propose` et l’adaptateur
  Omega `ai` acceptent un modèle local opt-in (`AEGIS_AI_COMMAND`), dont les
  sorties restent `CANDIDATE`/`UNPROVED` jusqu’aux oracles.
- **Règles et compilateurs.** `--sync-lean-db official` valide un pack local
  `AEGIS_OFFICIAL_DB_PATH` uniquement si chaque entrée porte `LEAN_OK` et un
  `lean_sha` ; aucun pack de 5 000 règles n’est fabriqué à la volée.
  `--export-compiler-rule` expose les templates InstCombine/ISLE/Cranelift.
- **Workflows et frontend.** `aegis-watch` surveille localement les sources ;
  `--deobfuscate-mba` réduit les motifs MBA supportés après vérification ;
  le frontend WAT accepte le sous-ensemble SIMD128 déjà certifié (`i32x4.add/sub`,
  bitwise `v128`, `i8x16.swizzle`) ; `--energy-report` documente le modèle
  analytique pJ et `--emit-edge-tests` exporte des tests C/Rust après preuve.
- **Performance sans compromis.** Le moteur Rust et le frontend conservent
  `-O3` avec LTO fat, les binaires natifs sont strippés, les variantes IR ne
  différant que par un champ immédiat inutilisé ne sont prouvées qu’une fois,
  et le menu Colab s’initialise une seule fois.
- **Métadonnées de version.** `--version` utilise `_version.py` aussi lors de
  l’exécution directe du script, et les rapports `bench_compare` ne contiennent
  plus d’ancienne version codée en dur.
- **Fail-soft explicite.** Les modèles, solveurs et packs externes absents
  retournent `UNAVAILABLE` ; aucune preuve, aucun CEX incomplet et aucun
  artefact non certifié ne sont inventés. Les patchs source sont limités aux
  fonctions à expression et aux paramètres entiers à largeur fixe ; le
  portfolio valide chaque modèle SAT contre l'évaluateur IR avant de le rendre.

## 0.6.2 — empreinte toolchain, mémo Lean audité et CLI CI

### Chaîne de preuve, cache et performance

- **`toolchain.py`** : empreinte des versions du projet, de Python, Lean,
  Bitwuzla, Rust et Clang, sel de cache dérivé des outils qui participent au
  verdict, et diagnostic `--self-test`. Un changement de Lean ou de Bitwuzla
  produit une nouvelle clé de cache : cache MISS, jamais de trust.
- **`perf_trace.py`** : spans et compteurs opt-in avec
  `AEGIS_PERF_TRACE=1`, pour attribuer le temps sans modifier les verdicts.
- **Mémo Lean process-local** (`AEGIS_LEAN_MEMO=1`) : seules les preuves
  réellement `OK` sont rejouées, avec audit `memo_replay` ; les CEX, FAIL et
  timeouts ne sont jamais mémorisés et le mémo est désactivé en `--strict-tcb`.
- **Course Rust ∥ SMT** : arrêt précoce lorsque `best_known <= lower_bound`,
  sans affaiblir les oracles ni les preuves finales.
- **Compilation Rust CI** : mode rapide `AEGIS_FAST_COMPILE`, correction du
  panic `index out of bounds` pour les specs avec plus de deux entrées et
  fermeture explicite du stamp d’extraction pour éviter les fuites de descripteurs.
- **Lean/LSP et workers** : arrêt propre des processus, gestion des groupes
  POSIX, diagnostics LSP fiabilisés et nettoyage des enfants Lean/SMT.

### CLI et rapports

- **`--self-test`** : diagnostic fail-soft de l’installation ; les outils
  absents sont reportés `ABSENT`, seul un étage disponible mais cassé échoue.
- **`--require {proved,candidate,any}`** : filtre les codes de sortie CI.
  `proved` exige une preuve effective (y compris un cache prouvé),
  `candidate` accepte aussi un candidat non prouvé **sans écrire d’artefact**,
  et `any` accepte tout verdict pipeline. Les erreurs d’intégrité, de coût ou
  d’export conservent leurs codes d’erreur.
- Les rapports JSON du CLI contiennent désormais l’empreinte `toolchain`.
- La fixture `benchmarks/golden_verdicts.json` est régénérée pour refléter le
  passage de `feistel1` à un bloc.

## 0.6.1 — kernels Rust parser + extraction, durcissement

### Roadmap 0.6.1 — généralisations frontend & synthèse sur code réel

- **P0 — Compatibilité Clang/LLVM réel.**
  - **Labels numériques anonymes** (`ll_ast.py`) : à `-O0` + mem2reg,
    Clang 18+ génère des labels numériques (`4:`, `6:`, `8:`) pour les
    if/else. Le parseur et `lift_diamonds` reconnaissent ces losanges
    anonymes et les convertissent en `select` sans branchement.
  - **Abaissement `llvm.cttz` / `llvm.ctlz`** (`ll_ast.py`) :
    `@llvm.cttz.iN` / `@llvm.ctlz.iN` (`__builtin_ctzll` /
    `__builtin_clzll`) sont traduits en IR pur via recherche
    dichotomique + `select` (sans branchement), pour les largeurs
    8/16/32/64. Essentiel pour la compression, les bitmaps et le
    hachage. Les autres intrinsèques restent i64-only (fail-closed).
  - **Kernels Rust ON par défaut** : `AEGIS_RUST_PARSE` et
    `AEGIS_RUST_EXTRACT` sont activés par défaut (fallback fail-soft
    vers Python si rustc absent ou échec). Désactiver avec
    `AEGIS_RUST_PARSE=0` / `AEGIS_RUST_EXTRACT=0`. Divise par ~2 le
    temps de parsing/extraction sur les gros `.ll`.
- **P1 — Boucles dynamiques et certification de codecs.**
  - **`--extract-loop-bodies`** (`spec_extract.py`) : au lieu de rejeter
    toute fonction contenant une boucle à borne dynamique (back-edge),
    les segments de calcul pur à l'intérieur sont extraits via l'AST
    (`ast_scan_blocks`) et optimisés en conservant le contrôle de flux
    de la boucle intact — la fonction n'est plus rejetée, ses segments
    purs deviennent des candidates.
  - **`--prove-inverse ENCODE DECODE`** (`cli.py`) : soumission de deux
    fonctions LLVM IR mono-blocs SSA pures (unaire, largeurs
    8/16/32/64) avec génération automatique du théorème Lean 4
    `decode (encode x) = x` vérifié par `bv_decide`, garantissant
    l'absence totale de perte de données (lossless) pour les codecs,
    la sérialisation et le bit-packing. Composition DAG SSA générale
    (ops arithmétiques/logiques/shifts) ; fail-closed : multi-bloc,
    mémoire, appels ou formes non supportées → refus explicite.
- **P2 — Synthèse arithmétique et vectorisation avancée.**
  - **Instructions BMI2** (`ir.py`, `uarch_twin.py`) : `pext`, `pdep`,
    `bzhi` ajoutées à l'IR scalaire avec sémantique d'évaluation de
    référence, coûts matériel (pext/pdep coût 3, bzhi coût 1) et
    lowering micro-architectural x86 (fail-closed sur autres arch).
    Utiles pour le bit-packing et la manipulation de masques.
  - **Coalescing mémoire non aligné** (`mem_vec.py`) : nouvelle forme
    `(64, 2)` → `<2 x i64>` (128 bits SIMD) avec align 8 ; si le
    pointeur de base porte l'attribut `noalias`, l'exigence
    d'alignement est relâchée à `align 1` (P2.3).
  - **const_mul récursif** : déjà en place via
    `_union_const_mul_chain` dans `egraph.py` (union d'un e-node
    `mul(base, c)` avec le sous-arbre add/sub/shl reconstruit).

- **`ll_parser.rs` — parser LLVM IR Rust in-process (chantier P0).** Fusion
  du lexer et du parseur récursif en un seul binaire Rust : les types sont
  internés dans une table JSON unique (références par index) et les clés
  JSON sont raccourcies, ce qui réduit le payload d'échange. Gain mesuré
  sur fixture 673 Ko : **×1.9 bout-en-bout** (−47 % de temps), **×5.7**
  pour le kernel pur. Branchement dans `ll_ast.py` : `parse_module`
  renamed `_parse_module_py` (référence), seuil 4096 octets, hydratation
  JSON→dataclasses avec fallback, opt-in `AEGIS_RUST_PARSE=1` (défaut OFF).
- **`egraph_extract.rs` — extraction e-graph DAG-aware en Rust (chantier
  P1).** Port fidèle de l'algorithme Python optimisé (fermeture
  descendante + Dijkstra sur dépendances AND pour la borne inférieure,
  puis `solve()` mémoïsé anti-cycle avec coûts exacts récursifs), kernel
  optimisé (e-nœuds numérotés globalement, compteurs en vecteurs plats,
  enfants triés/dédupliqués au parsing). Seuil d'activation mesuré :
  `_EXTRACT_MIN_CLASSES = 256` (le subprocess fixe ~5 ms rend Rust plus
  lent en dessous ; au-dessus, sur gros e-graphs saturés où Python
  explose, Rust prend l'avantage). Opt-in `AEGIS_RUST_EXTRACT=1`.
- **Durcissement P3** : version unique `_version.py` (`0.6.1`) importée
  partout (plus de versions en dur) ; playground `app.py` protégé contre
  les corps POST > 64 Ko (HTTP 413) et les recherches concurrentes
  (Semaphore, HTTP 429) ; détection RAM Windows via
  `ctypes.GlobalMemoryStatusEx` dans `resources.py` ; nouveaux kernels
  Rust ajoutés au wheel PyPI (`pyproject.toml` + vérification
  `pypi-publish.yml`).
- **CI** : sous qemu-user (`AEGIS_EMULATED=1`, job riscv64), les kernels
  Rust ne sont **pas compilés** à la volée (rustc émulé trop lent) — repli
  fail-soft sur les implémentations Python de référence ; le trigger
  `push` du workflow est restreint à `main` pour éliminer le doublon de
  runs push + pull_request en parallèle sur une PR (contention CPU qemu).
- **Fail-closed inchangé** : aucun kernel n'est dans la TCB — le juge
  reste Lean 4 `bv_decide` + `#print axioms`. Les portages sont
  **activés par défaut en 0.6.1** (`AEGIS_RUST_PARSE` / `AEGIS_RUST_EXTRACT`
  ON, désactivables avec `=0`), fallback Python silencieux en cas
  d'échec — la référence Python reste le juge de parité.

### Correctifs de performance CI (0.6.1, PR #94/#95)

- **Court-circuit « spec déjà optimale »** (`pipeline.py`) : si la borne
  inférieure prouvée ≥ coût de la spec et qu'aucun candidat à gain
  strict n'existe, Rust/SMT sont sautés → `no_strict_gain` en **0.0 s**
  au lieu de ~22 s (ex. `x+42`). Désactivé en mode `--fast` pour
  préserver le forwarding des CEX à l'engine (tests CEGIS).
- **Plafond specs denses 64 bits** (`pipeline.py`) : specs avec ≥2 mul
  par constantes impaires denses, OU 1 mul dense + ≥3 ops bit
  (xor/and/or/shift/rot), OU ≥5 ops bit chaînés → budgets plafonnés à
  **15 s SMT / 60 s Rust** au lieu de 600 s. Couvre fmix64, xxh64,
  splitmix64, fnv1a, xorshift_mix (608 s → 26 s).
- **`engine_timeout` par profil de ressources** (`resources.py`) :
  eco 30 s / balanced 60 s / max 300 s / extreme 1200 s au lieu de
  600 s fixe — le pire cas CI est borné proportionnellement.
- **`MAX_INPUTS` Rust 2 → 4** (`engine.rs`) : les fonctions à 3-4
  paramètres (ex. `speck_round` : x, y, k) ne sont plus rejetées en
  `INVALID_SPEC`.
- **Feedback CI temps réel** (`spec_extract.py`) : progression ⏳/✅ par
  fonction avec temps écoulé — fini le long silence pendant les preuves.
- **Verrou de compilation Rust inter-processus** (`engine.py`) :
  `fcntl.flock` sérialise la compilation entre workers
  ProcessPoolExecutor — finit les doubles compilations ~60 s avec
  `--jobs auto`.

**Impact mesuré CI clang-corpus** : **11 min 31 s → 1 min 55 s (÷6)**,
temps total oracles réels 670 s → 169 s (×4).

## 0.6.0 — chantier Python→Rust : fondation et premier kernel

- **Audit code mort** : 0 module orphelin sur 42 (les 6 findings vulture à
  confiance élevée sont nettoyés dans cette version — imports/variables
  inutilisés). Le dépôt est sain ; l'allégement viendra des portages.
- **`ll_lexer.rs` — premier kernel du portage Rust du parser LLVM IR.**
  Mesure honnête (fixture 369 Ko) : le tokenizer `re` Python tourne en C
  et le parse TSV d'un subprocess coûte plus que ce qu'il rapporte — le
  VRAI goulot est le parser récursif pur-Python (**62 % du temps de
  `parse_module`**). Le kernel lexer est la première brique : le parser
  Rust (0.6.x) consommera ses tokens in-process, sans sérialisation.
  En attendant : **opt-in** (`AEGIS_RUST_LEX=1`), fail-soft total (rustc
  absent, échec de compilation, sortie malformée ou canary divergent →
  retombe sur le tokenizer Python, référence), canary d'équivalence par
  processus, tests d'équivalence sur batterie de cas limites (quirks
  du tokenizer répliqués à l'identique : `0x10` → `num`+`id`, hex
  atteignable seulement via `+0x…`, cmt_block qui avale `!…`).
- **Le kernel n'est PAS dans le TCB** : un lexer ne participe jamais à une
  décision de statut — le juge reste Lean. La chaîne fail-closed est
  inchangée.
- **Roadmap 0.6.0** (`docs/ROADMAP-0.6.0.md`) : portage du parser Rust
  (goulot mesuré), extraction e-graph en Rust — chaque portage derrière
  un flag, défaut OFF, bench en CI, pur `std`.
- **Retours Colab intégrés** (tests utilisateurs v0.6.0) :
  - **Identités e-graph supplémentaires** (sonores, vérifiées
    exhaustivement en 8 bits + échantillonnage 64 bits) : `x + (0 - y)` →
    `x - y` (gain strict 5→4 sur les formes à négation explicite),
    `(x | (x-1)) + 1` → `x + (x & -x)`, `x & ~y` ↔ `x ^ (x & y)`,
    `(x ^ y) & x` → `x & ~y`, `~x & (x-1)` → `(x & -x) - 1`. Note
    d'honnêteté : l'identité suggérée `(((x | (x-1)) + 1) & x) == 0` est
    FAUSSE en général (x=20 → 16) — elle n'a PAS été intégrée ; seules les
    identités prouvées le sont.
  - **`--lean-db` : lookup retenté sur la forme normalisée e-graph** quand
    l'empreinte canonique de la spec brute rate (les variantes syntaxiques
    équivalentes fusionnées à l'étage 0 augmentent le taux de hit O(1)) ;
    le candidat reste intégralement re-vérifié par les oracles.
  - **`--rewrite-ir` : rendu des ops `udiv`/`urem`** (diviseur constant
    non nul ; div-by-zero → bloc inchangé, fail-closed) **et `mulhu`**
    (expansion i128 `zext` + `mul` + `lshr 64` + `trunc`) — les candidats
    constdiv 64 bits sont désormais réécrits dans le `.ll`.
  - **Ergonomie CLI** : `y` dans `--expr` passe l'arité à 2
    automatiquement (plus de `ValueError : la variable y exige arity=2`) ;
    `--emit-simd-c`/`--emit-simd-rust` préviennent DÈS LE PARSING quand
    la combinaison est vouée à l'échec (`--scan-file`, largeur non
    vectorisable, opérations hors sous-ensemble SIMD) au lieu d'un refus
    en fin de pipeline.

## 0.5.9 — packaging PyPI

- **Publication PyPI automatique** (`pypi-publish.yml`) : à la publication
  d'une release GitHub, le workflow construit sdist + wheel et les publie
  sur PyPI via **trusted publishing OIDC** — aucun jeton API stocké. Le
  workflow est fail-closed : vérification du contenu du wheel (les 5
  kernels `.rs` + 2 locales) et smoke test d'installation en venv propre
  avant tout upload.
- **Correctif packaging** : `engine_word.rs` et `kb_ext.rs` (`include!`-és
  par `engine.rs`, hachés par le TCB) étaient absents du `package-data` —
  un wheel sans eux livrait un moteur Rust cassé. Désormais embarqués.
- **`MANIFEST.in`** : sdist complet (LICENSE, CHANGELOG, kernels `.rs`,
  locales, modules racine `menu`/`app`/`boot`/`colab_setup`) ;
  `__pycache__`/`.cache`/`.build` exclus.
- **Description PyPI en anglais**, alignée sur la vitrine de la release.

## 0.5.8 — rapidité, usage ciblé, corpus clang réel en CI

- **Déduplication des blocs identiques** (`spec_extract`, défaut actif,
  `--no-dedup` pour désactiver) : sur un corpus réel, l'inlining et les
  helpers répétés produisent des blocs IDENTIQUES dans plusieurs
  fonctions. Deux blocs de même (prog, consts, n_inputs) produisent le
  MÊME théorème d'équivalence — un seul passage pipeline par contenu
  unique, résultat répliqué sur chaque occurrence (champ `dedup` sur les
  répliques, note explicite dans le rapport). Le statut répliqué est
  celui de la preuve RÉELLE du contenu identique : jamais un statut
  inventé, aucun refus masqué. `--jobs` s'applique aux contenus uniques,
  l'ordre du rapport reste déterministe.
- **`--jobs auto`** : N = nb de CPU (plafonné à 8) — plus besoin de
  mesurer la machine avant un run de preuves parallèle.
- **`--functions f1,f2`** : traite seulement ces fonctions (noms
  exacts) — usage itératif ciblé (re-scan + re-preuve d'une seule
  cible) ; refus propre (code 2) si aucune ne correspond.
- **Schéma JSON `aegis_spec/2`** : `meta` gagne `jobs`, `dedup`,
  `functions` ; `summary` gagne `blocks_unique` et `dedup_saved`.
- **Corpus clang réel en CI** (nouveau job `clang-corpus`) : les sources
  C du dépôt (`benchmarks/spec_corpus/*.c`) sont compilées par le VRAI
  clang du runner (`-O1 -S -emit-llvm`), passées à `spec_extract
  --prove` (Lean 4.28.0 + Bitwuzla réels) et les invariants fail-closed
  sont re-vérifiés (`benchmarks/ci_corpus_check.py`) : aucun statut
  inventé, aucune EXCEPTION de pipeline, chaque rejet a une raison
  explicite du périmètre, couverture frontend et preuves ≥ seuils
  calibrés. Assurance « sans bug » bout en bout sur IR généré par
  clang, pas seulement sur fixtures manuscrites.

## 0.5.7 — abaissage fidèle complet des largeurs étroites

- **Fin de la dette d'abaissage iN** (`aegis_bv/frontend.py`) : le
  garde-refus de largeur de 0.5.5 (tout scalaire iN≠i64 refusé car
  l'abaissage n'était pas fidèle) est remplacé par un abaissage PROUVÉ
  fidèle : chaque valeur i8/i16/i32 est représentée zero-extendue dans
  l'IR 64 bits, dans [0, 2^w) — binops add/sub/mul et shl/ashr masquées
  à la largeur (2^w divise 2^64, le masque de sortie est exact), and/or/
  xor/lshr/udiv/urem/select fermés sur [0, 2^w), icmp non signés fidèles
  sur opérandes in-range. Les paramètres iN sont masqués à l'entrée du
  bloc (l'induction sur les entrées couvre alors tout l'espace) et les
  constantes iN sont réduites modulo 2^w à la collecte.
- **ashr iN fidèle** : extension de signe exacte en 3 instructions
  (and mask_w ; xor bit de signe ; sub bit de signe) puis ashr 64 bits,
  masque de sortie — le résultat signé 32 bits est exact pour toute
  entrée in-range.
- **icmp signé iN fidèle** : chaque opérande est étendu de signe
  (même trick), puis `icmpslt` 64 bits ; les prédicats inverses
  (sge/sle) gardent leur `xor 1`. La comparaison signée de valeurs
  zero-extendues étendues de signe coïncide exactement avec la
  sémantique LLVM à la largeur w.
- **Refus restants, explicités** : `i128` seul (ne tient pas dans le
  mot 64 bits — dette documentée), classé `largeur` par
  `ll_unfaithful_reason` (remplace `ll_narrow_reason`, supprimé).
  Aucun refus n'est masqué : `ashr i32` et `icmp slt i32` sont
  désormais EXTRAITS et PROUVÉS, pas tolérés.
- **Fuzz étendu** (`tests/test_fuzz_ir.py`) : le générateur IR émet
  désormais `ashr iN` (immédiat < w) et des `icmp` signés iN suivis de
  `select` ; 122 blocs aléatoires vérifiés contre l'évaluateur de
  référence LLVM indépendant (kinds bin/icmp/select, sémantique signée
  à la largeur).
- **Verdicts dorés régénérés** : `sar32` et `cmp_slt32` passent de
  `reason=largeur, blocks=0` à `reason=None, blocks=1` (changement
  justifié, détecté par le test de bascule — repositionné sur le corps
  i128 toujours refusé) ; `benchmarks/golden.py` : conformes.
- **Banc Rust en CI** (`.github/workflows/ci.yml`) : nouveau job
  `bench-rust` (build release std pur + smoke 20 échantillons, schéma
  `aegis_bench/1` et les 8 kernels validés) ; `benchmarks/**` déclenche
  désormais la CI sur push et PR.
- **Alignement de version** : 0.5.7 (paquet, pyproject, CHANGELOG,
  READMEs, CONTRIBUTING, ARCHITECTURE, template d'issue, assertions).

## 0.5.5 — performance et hygiène

- **Encodage SMT de localisation RETIRÉ** (`smt_loc.py` supprimé, hook
  `AEGIS_SMT_LOC` retiré de `smt_synth.py`) : le bench promis depuis la
  V21.2b a été exécuté (6 specs utf8/b64/ct, Bitwuzla, with/without) →
  **+2,4 % de temps (bruit), aucun gain de synthèse** (coûts et statuts
  identiques). Règle appliquée : « identique ±5 % → retirer ». Le module
  ne produisait que des candidats — aucun oracle, aucune preuve n'est
  affectée. La classe de test devient `TestCegisM2` : le end-to-end m=2
  est conservé sans l'encodage (le bug historique
  `value '2' does not fit into a bit-vector of size '1'` ne peut plus
  survenir).
- **Extracteur SPEC acyclique** (`benchmarks/spec_extract.py`) :
  mesure HONNÊTE de la couverture frontend sur un corpus LLVM réel
  (SPEC CPU 2017 compilé `clang -S -emit-llvm`, ou tout arbre de .ll).
  Classification fail-closed par fonction (boucle/back-edge, mémoire
  `load`/`store`, appel — rejets explicites avec fichier:ligne, jamais
  masqués), extraction des blocs purs (chemin `scan_ll_blocks` testé),
  option `--prove` (pipeline complet par bloc, statuts honnêtes).
  Sorties reproductibles from scratch : JSON + Markdown
  (`benchmarks/spec_acyclic.json`, `docs/spec_acyclic.md` générés au
  run). 7 tests dédiés (classification, priorités, résumé, rapport).
- **Banc `--jobs N`** (`benchmarks/run.py`, opt-in) : pré-calcul des
  optimisations en parallèle via `ProcessPoolExecutor`, un worker par
  banc avec `engine_threads=1` — sur une petite machine, N bancs en
  parallèle à 1 thread battent N/2 bancs séquentiels à 2 threads
  (mesuré Colab 2 vCPU). Défaut 1 = séquentiel, comportement inchangé ;
  la mesure llvm-mca reste séquentielle et identique.
- **Items de la table de perf vérifiés déjà intégrés** (aucun code
  changé, audit 0.5.5) : serveur Lean persistant branché depuis 0.4.5
  (`run_lean` → `run_via_server`, repli subprocess fail-soft), étage
  constdiv spécialisé (Bitwuzla `SKIPPED`, pré-évaluation exhaustive
  ≤ 16 bits), lower-bound early exit (`_lower_bound_cost` +
  `AEGIS_UARCH_MAX_PROOFS` borne les preuves multi-candidats), cache
  CI du moteur Rust (`actions/cache`).
- **Alignement de version** : 0.5.5 (mêmes 9 fichiers + assertions).

## 0.5.4 — correctifs fail-closed, `icmp` complet, ARM64 natif

- **Correctif fail-closed du reporting `[TCB]`** (`pipeline.py`, rapport
  d'audit ARM « nl048 : verdict=PROVED avec `sorryAx` ») : la ligne
  `[TCB] pipeline … verdict=PROVED` décrivait le statut Lean du DERNIER
  étage tenté — le FAIL d'un candidat refusé pouvait fuir dans une ligne
  PROVED (« lean=FAIL, axiomes [sorryAx] »), ressemblant à une violation
  fail-closed alors que le gating de preuve lui-même était sain (chaque
  candidat promu a passé `certify_ex` + audit `#print axioms`). La ligne
  affiche désormais le statut audité du candidat retenu ; le refus du
  perdant reste visible dans le log et dans `lean_info`. Aucune preuve
  n'est relâchée : c'est un correctif d'affichage, pas de preuve.
- **Gain `[TCB]` sur tous les chemins** : le chemin CANDIDATE
  (lean="defer") affiche maintenant `cost=… (spec=…, gain=…)` comme les
  chemins PROVED et CACHED.
- **Correctif d'émission NEON** (`emit_simd.py`, attrapé par le nouveau
  job CI ARM64) : `_neon_const` émettait `vcombine_u32(vcreate_u32(lo,
  vcreate_u32(hi)))` — parenthèse fermante manquante sur le premier
  `vcreate_u32` — code aarch64 invalide, invisible sur le CI x86 (bloc
  `cfg`-gated). Émission corrigée et validée par compilation croisée
  `--target aarch64-unknown-linux-gnu` ; assertion de régression sur la
  forme source dans `test_neon_rust_emission`. Les 2 tests de compilation
  réelle AVX (C et Rust) sont gardés x86 (le code émis est x86 par
  conception : `-mavx*` et `__m128i` n'existent pas sur un hôte ARM).
- **`icmp` : décomposition complète des 10 prédicats** (`frontend.py`) :
  `ne`, `ugt`, `uge`, `ule`, `sge`, `sgt`, `sle` sont abaissés en
  `eq`/`slt` + `xor 1` (opérandes permutés quand nécessaire). `if
  (x != y)` et les comparaisons signées/non signées du clang réel ne
  sont plus rejetées (KeyError 'ne'). Aucun oracle modifié ; validé par
  différentiel select sur les 10 prédicats.
- **ARM64 natif** (`uarch_twin.py`) : détection CPU via `/proc/cpuinfo`
  (`CPU part`) mappant Cortex-X4/A720/A520 → `neoverse-v2`,
  A710 → `neoverse-n2`, A78 → `neoverse-v1`, A76/A73 → `neoverse-n1`
  (fail-soft → `generic`) ; `llvm-mca` reçoit une cible réelle au lieu
  de `x86-64` sur un hôte aarch64. Alias d'architecture
  `arm64_cortex_a720`/`arm64_cortex_a520`/`arm64_cortex_x4` →
  `arm64_neoverse_v2` (approximation documentée, comme
  Alder Lake → Golden Cove). Mesures hôte : [docs/arm64.md](docs/arm64.md)
  (Exynos 1580 : 8/8 `div_*` PROVED ~43 s, 4/4 démos ~85 s, ratio
  2,4–4,5× vs CI x86).
- **Job CI ARM64** (`.github/workflows/ci.yml`) : `arm64-core` sur
  `ubuntu-24.04-arm` — rustc, `pip install -e .`, `py_compile`,
  compilation native des 3 kernels Rust, suite complète (Lean/Bitwuzla
  absents → skips automatiques ; les preuves restent certifiées par le
  job x86).
- **Banc `--cold`** (`benchmarks/run.py`) : vide le binaire du moteur
  Rust (`.build`) et le cache de preuves avant le run — timings à froid
  honnêtes ; le mode est noté dans le résumé et le rapport Markdown.
- **Documentation ARM64** : `docs/arm64.md` (détection CPU, alias,
  job CI, limitations llvm-mca in-order, ratios de temps Lean).
- **Alignement de version** : 0.5.4 dans `__init__.py`, `pyproject.toml`,
  `app.py`, `CONTRIBUTING.md`, `ARCHITECTURE.md`, `README.md`,
  `README.fr.md`, template d'issue et assertions de version des tests.

Note historique : le commit `ece3986` est titré « 0.5.1 » (titre du PR
#61, ramasse tout des chantiers 0.5.1 reportés) mais a été mergé APRÈS
les commits 0.5.3 (`a1cf947` #60, `7a6464c` #62) — son contenu
(inlining, SROA, boucles symboliques, SLP large, SIMD horizontal) fait
partie de la lignée 0.5.3+.

## 0.5.3 — getelementptr + br/phi en diamants acycliques (phi/br/gep terminé)

- **`br`/`phi` abaissés pour les DIAMANTS ACYCLIQUES** (`frontend.py`,
  `_lower_ll_cfg`) : le CFG est reconnu par blocs ; les bras d'un diamant
  sont émis séquentiellement avec renommage SSA frais, chaque `phi` de la
  jointure devient `select i1 %c, vT, vF`. Supporté : plusieurs phi
  simultanés, types iN et ptr, triangles à bras vide (if sans else,
  prédécesseur = bloc du branchement), enchaînement de diamants
  (jointure = tête du suivant), bras vides, constantes dans les bras.
  SAIN car l'IR modélisé est pur — SAUF les instructions poison
  (udiv/urem/sdiv/srem dans un bras = exécution spéculative non prouvée)
  qui sont REFUSÉES.
- **Refus fail-closed explicites** : boucles/back-edges (`loop/back-edge
  not modeled — 0.5.3 : SSA acyclique seulement`), diamant imbriqué dans
  un bras, bras avec `ret`, phi à plus de 2 prédécesseurs, phi
  multi-edge (même label deux fois), phi dont les prédécesseurs ne
  correspondent pas aux branches, valeur définie dans un bras et
  utilisée hors phi, bras partagé par plusieurs prédécesseurs,
  jointure partagée par plusieurs diamants, condition de branchement non
  définie, br inconditionnel non linéaire.
- **Champ `cfg=linear|diamond` dans la ligne `[TCB] pipeline`**
  (`pipeline.optimize(cfg=...)`) : savoir si un bench tournait sur un
  diamant pendant les runs comparatifs. Le CLI (`--ll`) le renseigne
  automatiquement via `parse_ll(..., return_cfg=True)`.
- **`getelementptr` abaissé en arithmétique d'adresses** (`frontend.py`) :
  un pointeur est une BitVec 64 ; gep est abaissé à la frontière en
  mul/add linéaires (`base + Σ idx_k · sizeof(ty_k)`). Aucun oracle
  (egraph, Rust, SMT, Lean) n'est modifié. Supporté : scalaires
  (i8→1, i32→4, i64→8, i128→16), vecteurs `<N x iW>`, tableaux
  `[K x T]` (descente récursive des scales), indices symboliques et
  constants mélangés, gep chaînés, `icmp`/`select` sur pointeurs
  (comparaisons d'adresses pures), `ptrtoint`/`inttoptr` en alias purs.
- **Choix DOCUMENTÉ — `inbounds`** : accepté comme arithmétique pure,
  car le pipeline ne produit que des réécritures d'équivalence — la
  précondition inbounds du programme original est préservée par toute
  réécriture équivalente, et Aegis n'ajoute jamais d'hypothèse
  d'inbounds lui-même (pas d'UB inventé).
- **Refus fail-closed** (jamais approximés) : structs (padding
  data-layout non modélisé), indices non-i64 (sext non modélisé),
  arithmétique directe sur un pointeur (utiliser gep puis ptrtoint),
  `ret ptr`, `freeze ptr`, base non pointeur, use-before-def.
- **Correctif frontend** : conv/freeze référençant le résultat d'une op
  binaire étaient refusés à tort (« registre inconnu ») — résolution
  différée en passe 2 via placeholders + garde anti use-before-def.
- **Tests** (`tests/test_053_gep.py`, 15 tests) : différentiel gep
  scalaire symbolique (y compris négatif wrap), repli d'indice constant,
  gep chaînés + inbounds, tableaux deux indices, icmp/select sur ptr,
  inttoptr→gep→ptrtoint, conv après bin, et les 7 refus fail-closed.
- **Tests** (`tests/test_053_cfg.py`, 15 tests) : diamant simple,
  multi-phi, triangle à bras vide, chaîne de deux diamants, constantes
  dans les bras, bloc linéaire (cfg=linear), et les 7 refus fail-closed
  (back-edge, diamant imbriqué, phi 3 prédécesseurs, multi-edge, valeur
  de bras hors phi, division spéculative) + champ cfg= de la ligne [TCB].
- **Version** alignée en `0.5.3` (paquet, pyproject, app, READMEs,
  CONTRIBUTING, ARCHITECTURE, template d'issue).

## 0.5.2 — rapidité du banc, couverture de tests dédiés, alignement

- **Panel de benchmarks allégé** (`benchmarks/suite.py`) : les blocs
  hash_4..7 (fmix64, SMT-hard — Bitwuzla UNKNOWN après épuisement du
  budget, ~4 min/run sans résultat mesuré) sont exclus du panel par
  défaut (`benches()` → 46 blocs) et restent disponibles via
  `benches(include_smt_hard=True)` (50 blocs, campagnes longues/tests).
- **Tests dédiés `ll_ast`** (`tests/test_ll_ast.py`, 33 tests) : parseur
  AST tolerant — types composés (vecteurs `<8 x i32>`/`<16 x i8>`,
  tableaux, structs littéraux et imbriqués, types nommés), attributs
  (`noundef`, `noalias`, `local_unnamed_addr`, `#0`), métadonnées
  (`!dbg`), drapeaux binaires (`nsw`/`nuw`), icmp/select/conversions,
  load/store/gep/call/phi/freeze, labels multi-blocs, segments purs et
  îlots (`pure_segments`/`pure_islands`), levage de diamants CFG.
- **Tests dédiés `mem_sym`** (`tests/test_mem_sym.py`, 15 tests) :
  forwarding store→load, chaînes de forwarding, élimination de lectures
  redondantes, invalidation conservatrice (`call`, store vers un autre
  pointeur, largeur différente, multi-blocs), raisonnement `noalias`,
  réécriture bout-en-bout et refus des fonctions avec commentaires,
  `memory_pass` certifié + fail-closed (certificat non prouvé).
- **Matrice des options documentée** (`pipeline.optimize` docstring) :
  compatibilités/conflits `fast` × strict TCB, `certify_ct`,
  `arch`/`mca_cpu` × `AEGIS_UARCH`, `use_cache` × `trust_cache`,
  `anytime_budget` × `engine_timeout`, `lean="defer"`.
- **CI** : la non-blocabilité du step benchmark est documentée
  (variance des timings sur runners partagés — surveillance via
  l'artifact `bench.json`, pas un seuil figé).
- **Version** alignée en `0.5.2` (paquet, pyproject, app, READMEs,
  CONTRIBUTING, ARCHITECTURE, template d'issue).

- **Correctif démo certifiée** (`colab_setup.run_demo`) : les statuts
  `CACHED_EXHAUSTIVE` (rejeu du cache exhaustif) sont comptés comme succès
  comme `PROVED`/`CACHED` — la démo mode 4 affichait « 0/4 » malgré 4
  livrables valides ; tests de régression (`tests/test_menu.py`).
- **Journal de tests consolidé** : `test_044..049_roadmap.py` +
  `test_050_release.py` fusionnés en `tests/test_roadmap.py` (214 tests,
  classes et fixtures inchangées, zéro collision de valeurs — vérifié) ;
  le checklist de sortie courante reste dans `test_051_release.py`.

## 0.5.1 — inlining inter-procédural, SROA pile, boucles symboliques, SIMD nouvelle génération

- **Inlining sélectif des fonctions pures** (`ll_ast.inline_pure_callees`) :
  détection des fonctions pures définies dans le même module (aucun
  `load`/`store`/`call` externe/volatile, graphe d'appels acyclique —
  récursion directe ET mutuelle rejetée), inlining avec renommage SSA frais
  et branchement de retour propre, exécuté AVANT la découverte d'îlots
  purs ; vérification `opt -passes=verify` fail-closed.
- **SROA pile** (`mem_sym.sroa_pass`) : promotion des `alloca` scalaires
  i32/i64 non échappés mono-bloc en valeurs SSA directes (paires
  store/load de même largeur, lecture avant écriture refusée) — gagnée sur
  le certificat Lean 4 du modèle mémoire (`store_load_fwd`), hook dans
  `memory_pass` (rapport `"sroa"`).
- **Idiomes de boucles symboliques** (`ll_ast.loop_idiom_pass`) :
  accumulation linéaire `acc0 + N*C` (compteur symbolique `N`, garde
  `icmp ult`) et boucle de Kernighan abaissée en chaîne SWAR pure
  (12 instructions, sans `call`), chacune certifiée par un théorème Lean 4
  dédié (`linear_acc_*` / `kernighan_swar_*`, `bv_decide` sur 32/64 bits) ;
  hook `opt_aegis` avec preuve + `llvm_verify` (revert si FAIL).
- **SLP multi-largeurs** (`mem_vec.py`) : détection paramétrée par forme —
  `<8 x i32>` (align 32 prouvable, noyaux Lean `memvec_v8i32_*`, BitVec
  256) et `<16 x i8>` (align 16, noyaux `memvec_v16i8_*`, BitVec 128) en
  plus du `<4 x i32>` historique ; spans revendiqués partagés entre formes
  (aucun chevauchement inter-formes).
- **Réductions horizontales & masques vectoriels** (`ir.py`,
  `lean_judge`/`prog_to_lean`, `emit_simd.py`) : `vhadd32`/`vhxor32`
  (réduction de toutes les voies 32 bits vers la voie 0, voies hautes à
  zéro) et `vselect32` (sélection par voie selon le bit de signe du
  masque) sur 128/256/512 bits ; traduction Lean 4 `extractLsb'` ;
  intrinsèques AVX2/AVX-512 (`_mm256_blendv_epi8`,
  `_mm512_mask_blend_epi32` + `_mm512_cmplt_epi32_mask`) et NEON
  (`vbslq_s32`) — NEON refusé pour les réductions (fail-closed).
- **Alignement versions** : `0.5.1` dans `aegis_bv/__init__.py`,
  `pyproject.toml`, `app.py`, `CONTRIBUTING.md`, `ARCHITECTURE.md`,
  `README.md`, `README.fr.md` et le template de bug ; suite
  `tests/test_051_release.py` (inlining, SROA, boucles symboliques, SLP
  large, réductions/masques — différentiel + émission + garde Lean).
- **Correctifs CI (post-livraison)** : certificat Lean `linear_acc_*`
  réécrit en récurrence `Nat` + transfert `toNat` + `omega` (injectivité
  via `BitVec.eq_of_toNat_eq` — `BitVec.mk` n'existe pas dans le cœur
  Lean 4.28, où `BitVec w` est un synonyme de `Fin (2^w)`) ; serveur Lean
  (`lean_server.py`) : `wait` + fermeture des pipes au shutdown
  (ResourceWarning) ; `locales/` déplacé sous `aegis_bv/locales/`
  (embarqué dans le wheel via `package-data`, recherche package → dépôt →
  cache → téléchargement) ; compilation des kernels Rust en CI
  (`engine.rs` + fragments `include!`-és, kernels autonomes) ; test
  paramétré constdiv sur les 8 diviseurs du banc (chemins nat/split) ;
  ligne `[TCB] pipeline` enrichie du coût et du gain (`cost=N
  (spec=M, gain=…)`).
- **Correctif constdiv « kernel deep recursion » (P0 audit)** : le
  transfert `toNat` du juge Lean reposait sur une chaîne `simp only` dont
  le terme de preuve dépassait la profondeur du KERNEL sur les candidats
  mulhu imbriqués (div_1/2/3/5/7, erreurs `(kernel) deep recursion
  detected` que `try` n'attrape pas — erreur kernel, pas tactique) ;
  diagnostic par sondes CI (trace_state du but post-simp, théorème
  standalone reproduisant l'échec). Le chemin constdiv (faits présents)
  bascule sur un endgame sans `simp` : `show` sur corps zeta-expansé
  (defs + `let` consommés par defeq), transfert par `rw` lemma-par-lemma
  (3 passages `try`-protégés), normalisation des littéraux `v % 2^w` /
  `2^s` par `have … := by rfl`, strips + faits constdiv externalisés en
  théorèmes auxiliaires dans les DEUX modes (nat et split), purge
  `try clear` du contexte gras avant le `omega` final (contexte minimal
  `{hlt, hdm}`, forme validée par sonde CI). Aucun axiome ajouté, aucun
  `sorry` — `#print axioms` inchangé (liste blanche stricte) ;
  `linter.unusedSimpArgs false` dans le préambule Lean (bruit de linter
  uniquement, ne masque aucune erreur). Les fragments Rust `kb_ext.rs` et
  `engine_word.rs` sont `include!`-és dans `engine.rs` — leur vérification
  est déjà couverte par la compilation de `engine.rs` (audit P1 : fausse
  hypothèse d'un défaut).

## 0.5.0 — correctifs bench, parallélisme Rust, parité Minotaur, --compile-c

- **Chantier 1 — 4 correctifs issus du banc réel** : `benchmarks/suite.py`
  (`clang_metrics` sans `-emit-llvm` : llvm-mca analyse du vrai assembleur
  natif) ; `smt_synth.py` (encodage Bitwuzla fail-soft des opcodes
  vectoriels `vadd/vsub/vextract/vinsert/vperm/vsaddsat` 8/16/32 via
  `bv_extract`/`bv_concat`, plus aucun `KeyError` — BAD=0 sur 3000 points
  × {8,16,32} lanes) ; `lean_judge.py` (auto-référence Lean 4 des preuves
  constdiv corrigée via `_fact_aux_thms` — chaque `have` externalisé en
  `theorem …_aux`, ordre préservé) ; `benchmarks/run.py`
  (`resolve_resource_plan()` câblé : `--profile`/`AEGIS_PROFILE`, budget
  SMT du profil respecté).
- **Chantier 2 — parallélisme multi-cœur natif** : `engine.rs` parallélise
  la recherche énumérative avec `std::thread::scope` (100 % `std`, zéro
  crate) sur `threads` cœurs du profil actif ; collecte canonique
  DÉTERMINISTE de tous les candidats (tri coût, nb instr, clé programme) ;
  contre-exemples CEGIS propagés à tous les threads.
- **Chantier 3 — parité Minotaur** : pliage des tables de constantes
  (`ll_ast.fold_constant_luts` + `mem_sym.lut_fold_pass` — load in-bounds
  dans une globale `constant` → arbre select, fail-closed) ; sélection
  finale par cycles silicium réels (`pipeline.uarch_select_proved` +
  `uarch_twin.refine_with_mca`, `AEGIS_UARCH=0` pour l'ancien
  comportement) ; KnownBits ⇄ DemandedBits bidirectionnel (`kb_ext.rs`
  `db_value`/`db_prog`/`db_prune`, `egraph._db_folds`).
- **Chantier 4 — mode compilateur drop-in** : `aegis-bv --compile-c
  input.c -o output.c --emit-pcc proofs.json` (clang -O1 -S -emit-llvm,
  îlots purs optimisés + certifiés Lean 4 un à un, îlot non prouvé =
  inchangé, pack PCC scellé SHA-256 ; enveloppe multi-packs
  `aegis-pcc-multi` vérifiée pack par pack).
- **Chantier 5 — nettoyage & versions** : paquet de compatibilité `v13/`
  supprimé (shim MetaPathFinder obsolète ; pyproject, CI et tests
  alignés) ; README.md 100 % anglais, README.fr.md aligné 0.5.0 ;
  version `0.5.0` partout ; `tests/test_050_release.py` couvre les 4
  correctifs bench, le moteur multi-thread, le pliage LUT, la sélection
  uarch et `--compile-c`.

## 0.4.9 — constdiv Lean complet, casts zext/sext/trunc, noalias, CEGIS

- **Phase 1 — correctifs constdiv & budgets SMT** : preuves Lean 4 des
  divisions constantes restructurées (`const_div.lean_nat_facts` — pont
  `Nat.div_add_mod` + `omega`, formes hQ/hsp validées CI pour les `udiv`
  simples) ; les `urem`/`increment` (div_1/2/3/5) restent refusés
  FAIL-CLOSED par le kernel Lean (terme monolithique trop profond) —
  candidats conservés et validés exhaustivement côté
  `verify_rewrites_exact`, jamais de statut sans preuve ; timeout SMT
  Bitwuzla `balanced` 300 s → 15 s (`extreme` inchangé) ; court-circuit
  de la course Rust ∥ Bitwuzla dès qu'un étage spécialisé (constmul ou
  constdiv) fournit un candidat à réduction stricte de coût ;
  diagnostics `[TCB] run_lean` enrichis (stderr Lean tronqué).
- **Phase 2 — conversions de largeur de bout en bout** : `zext`, `sext`,
  `trunc` natifs (`ir.py` : évaluation exacte, k = largeur source via
  registre constant ; `egraph.py` : absorption composition + traversée de
  masque ; `lean_judge.py` : `zeroExtend`/`signExtend`/`extractLsb'` ;
  `engine.rs`/`engine_word.rs` : évaluation Rust miroir 8→128 bits, hors
  espace de recherche) — différentiel Python↔Rust et révalidation
  pipeline fail-closed.
- **Phase 3 — noalias & boucle CEGIS** : attribut `noalias` des
  paramètres parsé dans `ll_ast.py` (`Func.noalias_params`) et exploité
  dans `mem_sym.py` (résolution des bases via chaînes de `getelementptr`,
  store-to-load forwarding entre tableaux `noalias` distincts, restes
  conservatives) ; contre-exemples Bitwuzla/diff injectés immédiatement
  dans le jeu de tests L1 du moteur Rust (`--cex`) — familles entières de
  faux candidats éliminées d'un coup, oracles et preuves inchangés.
- **Phase 4 — consolidation** : versions alignées 0.4.9, suite
  `tests/test_049_roadmap.py`.

## 0.4.8 — Contrôle de flux complet, SIMD 8/16, synthèse non-linéaire

- **Phase 1 — contrôle de flux** : `ll_ast.lift_diamonds` (losanges
  `br`+`phi` à branches pures arbitraires → blocs linéaires à `select`,
  multi-`phi`, renommage SSA chirurgical), `unroll_small_loops` (boucles
  pures à compteur constant N ≤ 8, formes mono-bloc ET latch séparé,
  compteurs + accumulateurs + phis invariants, gardes fail-soft strictes),
  intégration `ast_scan_blocks` / `opt_aegis` (zones CFG prioritaires sur
  les fragments scanner).
- **Phase 2 — SIMD 8/16 bits + intrinsèques LLVM** : `vadd8/16`, `vsub8/16`,
  `vsaddsat8/16`, `vssubsat8/16` sur 128/256/512 (évaluation par voie,
  encodage Lean par tranches prouvé en CI, émission AVX2/AVX-512 `_mm*`,
  `_mm256*`, `_mm512*` + NEON `vqaddq`/`vqsubq`) ; intrinsèques
  `llvm.fshl/fshr/bswap/bitreverse/{u,s}{min,max}` abaissés en IR pur i64
  (fail-closed : toute autre signature reste refusée).
- **Phase 3 — synthèse non-linéaire** : `nonlin_synth.py` (reconstruction
  div/mod, réassociation mul, chaînes add/sub constantes) branché au
  pipeline (étage `nonlin`) ; preuves routées vers `toNat` + `omega` —
  là où le bit-blasting SMT des mul/div 64 bits explose.
- **Phase 4 — benchmark & consolidation** : `benchmarks/report_md.py`
  (tableau Markdown reproductible clang -O3 vs Aegis, verdicts, décompte),
  `--report` dans `benchmarks/run.py` ; corrections structurantes :
  DCE `parse_ll` à registres compactés, check slicer scoped par fonction,
  fusion CFG `opt_aegis` ; versions alignées 0.4.8.

## 0.4.7 — Preuves polymorphes universelles, Constant-Time certifié, PCC

- **Phase 1 — preuves polymorphes ∀ (w : Nat) étendues** : `lean_judge`
  gagne les modes bit-à-bit universels (`bitwise` : commutativité
  xor/and/or ; `bitwise_ac` : + associativité ; `bitwise_dm` : + De Morgan)
  via `simp` à réécriture ordonnée, aux côtés du mode algébrique `ring`
  (transfert `toNat` + `omega`) — garde `(hw : w ≥ 1)` sur tous les
  théorèmes génériques, escalade honnête (`certify_polymorphic_ex` :
  ring → bitwise → bitwise_ac → bitwise_dm → bv_decide, aucun OK sans
  Lean) ; `ir.prog_to_lean` gagne `width_sym` (émission générique
  `(c : BitVec w)`, rotations `w - amt` — sortie inchangée sans l'option,
  compat lean_sha des caches) ; le pipeline promeut automatiquement les
  règles prouvées en `proof_scope="PARAMETRIC_LEAN_OK"` (repli silencieux
  sur la preuve à largeur fixe ; `egraph._rule_widths` consomme les deux
  noms de scope).
- **Phase 2 — synthèse Constant-Time certifiée** : nouveau module
  `constant_time.py` (stdlib pur) — modèle de fuite `{"udiv", "urem",
  "select"}`, certificat Lean 4 à deux théorèmes (équivalence
  fonctionnelle `bv_decide` + absence structurelle de fuite
  `ct_safe = true` par `rfl` sur le profil d'opcodes embarqué), audit
  d'axiomes PAR théorème ; `branchless.force_branchless` élimine tout
  select (réécriture du suffixe généralisée : préfixe renuméroté,
  condition select = résultat direct d'un icmp) ; CLI `--certify-ct` /
  `--secret-inputs` : réécriture branchless forcée, candidats à
  udiv/urem/select rejetés, statut PROVED refusé si le certificat Lean CT
  échoue (fail-closed intégral, sans Lean compris).
- **Phase 3 — Proof-Carrying Code** : nouveau module `pcc_bundle.py` —
  `--emit-pcc CHEMIN.json` emballe code optimisé (C99/Rust émis en
  mémoire), IR canonique, source du théorème Lean certifié, audit
  d'axiomes, preuves polymorphe/CT et empreinte SHA-256 liée (payload
  canonique) ; `--verify-pcc CHEMIN.json` vérifie format, intégrité
  cryptographique (toute altération → `digest_mismatch`), cohérence
  théorèmes/axiomes et REJOUe le juge Lean 4 — jamais ok sans rejeu
  effectif ; versions alignées 0.4.7 (`__init__`, `pyproject.toml`,
  `app.py`, `CONTRIBUTING.md`, `ARCHITECTURE.md`, README, gabarit
  d'issue, bench_compare) + suite `tests/test_047_roadmap.py`.

## 0.4.6 — Beyond Minotaur (4 phases)

- **Phase 1 — tolérance au code LLVM réel** : découpage chirurgical par
  îlots purs (`ll_ast.pure_islands` — sous-graphes entiers/bit-à-bit
  isolés au milieu d'une fonction contenant `call`, boucles, flottants) ;
  pré-passe fail-soft `opt -passes=mem2reg` optionnelle
  (`opt_aegis.mem2reg_prepass`, `AEGIS_MEM2REG=1`) ; flags `nuw`/`nsw`
  par bloc dans le rapport `opt-aegis` (politique fail-closed : un bloc à
  drapeaux n'est réécrit que sous preuve inconditionnelle) ; lifting
  `phi` → `select` et templates *branchless* (`branchless.py` :
  abs/umin/umax/cmask 64 bits, formes XOR-masque prouvées par
  `bv_decide`) branchés comme générateur dans `optimize_ir` (le juge Lean
  reste seul arbitre).
- **Phase 2 — SIMD avancé** : nouvelles ops vectorielles 32 bits par voie
  dans `ir.py` (`vextract32`, `vinsert32`, `vperm32`, `vsaddsat32`,
  `vssubsat32`) avec évaluation différentielle, encodages Lean
  (`extractLsb'`/`concat`, formule d'overflow par bit de signe pour la
  saturation — sens = signe de l'opérande a) et émission C
  `<immintrin.h>` / Rust `std::arch` x86_64 (`emit_simd.py`) pour
  128/256/512 — la saturation 32 bits signée est émulée exactement (x86
  n'a pas d'intrinsic `adds/subs_epi32`) ; `vperm32` à masque constant
  uniquement (fail-closed).
- **Phase 3 — modèle de coût silicium & multi-racines** : `uarch_twin.py`
  gagne `port_pressure` (pression sur les ports d'exécution, goulot
  d'étranglement) et `resolve_arch` (alias `x86_64_alder_lake` →
  `golden_cove`, ValueError fail-closed sur arch inconnue) ;
  `egraph.extract_dag_exact_multi` : extraction multi-racines d'un même
  e-graph avec déduplication GLOBALE des e-classes partagées (le coût
  d'union compte chaque classe une seule fois, sous-arbres partagés émis
  une fois par `trees_to_prog`) ; repli fail-soft sur l'extraction
  par racine.
- **Phase 4 — consolidation** : version alignée sur 0.4.6 partout
  (`__init__`, `pyproject.toml`, `cli.py`, `bench_compare.py`, README,
  ARCHITECTURE) ; suite `tests/test_046_roadmap.py`.

## 0.2.0a0 — pré-alpha

- Nouveau module `aegis_bv/omega_brain.py` : orchestrateur méta-cognitif Ω
  (boucle fermée générateurs → juge → mémoire SQLite), budgets stricts,
  chaîne d'audit SHA-256 intègre, rapport fail-closed (un statut de succès
  sans évidence complète est impossible par construction).
- Nouveau module `aegis_bv/tcb_guard.py` : garde-fou TCB — audit
  systématique de chaque preuve Lean (artefact octet-pour-octet égal au
  code exécuté, axiomes dans l'allowlist, zéro sorry), validation IR
  anti-DoS, noyau natif Rust (SHA-256 + validation + coût) compilé à la
  volée et contre-vérifié différentiellement : au moindre désaccord avec
  le Python de référence, le noyau est désactivé et tout est recalculé.
  Registre SQLite WAL (`AEGIS_TCB_LEDGER=0` pour désactiver) — jamais une
  autorité de verdict.
- Nouveau module `aegis_bv/uarch_twin.py` : jumeau micro-architectural
  (x86-64 / arm64 / riscv, scalaire 8-64 bits et vectoriel 128/256/512)
  avec noyau Rust différentiel (fusion shift+add type `lea`, estimation
  cycles/uops/ports) — estimation uniquement, jamais une source de
  verdict de preuve.
- Pipeline : gardes TCB sur la spec ET chaque candidat avant toute preuve ;
  sélection et rapport `uarch` optionnels derrière `--arch` (plafond
  `AEGIS_UARCH_MAX_PROOFS`, défaut 3) ; les gardes existants (SIMD,
  diagnostic) passent en premier — diagnostics inchangés.
- CLI : `--arch`, `--omega-brain CHEMIN` (rapport JSON + code de sortie
  0/1/2, fail-closed : 0 uniquement si évidence validée ET tcb_guard OK).
- Bugs de parité corrigés dans les noyaux Rust embarqués (Qwen it.1-3) :
  parse error silencieuse qui tuait le noyau TCB, parseur 12 vs 13 champs,
  tie-break spill divergent, KeyError/panic sur add fusionné, garde de
  release divergente, entrées ABI en mode vectoriel, classes de métriques
  fausses (copie vec émise comme spillld), listing x86 sémantiquement
  infidèle (opérande perdue, confirmé par émulateur).
- `aegis_bv/tcb_guard.py` : les bornes IR (`consts_too_large` +
  `registers_too_large`) sont désormais TOUTES signalées (refus sans
  parcours) en Python comme dans le noyau natif ; sortie native hors
  bornes → noyau désactivé + recalcul Python intégral ; l'audit d'une
  preuve est historisé sous l'empreinte de la preuve ATTENDUE (un
  artefact substitué reste rattaché à la preuve qu'il prétend être).
- Vocabulaire fail-closed clarifié : `SUCCESS_STATUSES` (rapports) ne
  contient plus que `PROVED` — `OK` est un statut d'audit local et n'est
  jamais relu comme un succès de preuve.

## 0.1.1a1 — pré-alpha

- Bug : un registre pendant dans une spec (faute de frappe `--spec`, IR
  malformé) levait un `IndexError` brut profond (`prog_to_lean`,
  `prog_on_tests`) au lieu d'une erreur nommée — `validate_regs` vérifie
  désormais chaque référence (`r < entrées + constantes + temporaires
  définis`) aux trois points d'entrée et lève une `ValueError` qui nomme
  l'instruction fautive et le nombre de registres définis.
- Perf : `_semantic_merge` n'extrayait plus chaque e-classe avec une
  re-dérivation complète de la carte de coûts DAG (`O(classes²)` par passe
  de saturation) — une seule carte + mémos d'arbres partagés :
  **~2,3×** sur la passe (mesuré, classes extraites identiques).
- Perf : le tie-break d'extraction ne sérialise plus chaque arbre candidat
  (`str(tree)`) — la sérialisation n'a lieu que sur égalité exacte de
  (coût DAG, coût arbre, taille).
- Perf : `tree_to_prog` — registre de constantes indexé par dict (`O(1)`
  par nœud constant au lieu de `consts.index(v)` en `O(k)`).

## 0.1.1a0 — pré-alpha

- Le schéma de version marque explicitement le statut : `0.1.1a0` est une
  pré-release PEP 440 (pip n'installe pas sans `--pre`) — l'API et les
  résultats ne sont PAS garantis stables entre deux versions.
- Métadonnées de paquet complétées : classifiers (Development Status ::
  3 - Alpha), mots-clés, URLs du projet.
- Performances : `diff_check` ne régénère plus ses 256+16 vecteurs de test
  (base + aléatoires à graine fixe) à chaque appel — mis en cache
  immuablement par (entrées, largeur) ; `mask_for`/`sign_for` mémoïsés ;
  fast-paths dédiés `shl`/`lshr`/`icmpeq`/`icmpult`/`icmpslt`/`select` dans
  `prog_on_tests` (masque hissé hors boucle, ~4,5× sur un mix représentatif).
  Aucune sémantique changée : l'ancienne implémentation reste disponible
  (`ir.prog_on_tests_generic`) comme oracle différentiel, couvert par
  `TestProgOnTestsFastPath`.
- DX : templates de PR et d'issues (avec checklist fail-closed),
  `CONTRIBUTING.md`.
- Performances démarrage : le CLI passe de ~100-115 ms à ~35-40 ms
  (mesuré `-X importtime`, ~3×) — imports paresseux pour tout ce qui n'est
  nécessaire qu'une fois l'optimisation lancée : `urllib.request` (i18n,
  téléchargement de locale optionnel), `tempfile` (premier fichier temp),
  `hashlib` (première empreinte), `ThreadPoolExecutor` (première course
  parallèle), `shutil`/`random`/`subprocess` côté moteur. Aucun comportement
  changé : les modules patchés par les tests (`engine.subprocess`,
  `lean_judge.subprocess`, …) conservent leur import au niveau module.
  `LeanConfig` devient une classe simple à `__slots__` (dataclasses
  entraînait `inspect`, ~10 ms, pour deux booléens).

## 0.1.0

- Passage en versionnage sémantique standard (`MAJOR.MINOR.PATCH`) :
  les numéros internes de chantier (v24/v25) sont abandonnés au profit
  d'une version de projet unique. Aucun changement fonctionnel : le
  fail-closed (aucun PROVED sans preuve Lean effective + audit
  `#print axioms` propre) est inchangé.

## v25.2.0 — Au-delà de Minotaur sur les specs denses

- Mémoïsation NÉGATIVE des chaînes const-mul : un BFS épuisé (Rust
  `NO_CHAIN`/`BUDGET_EXHAUSTED` ou repli Python en échec) est un résultat
  déterministe, désormais mémorisé en processus ET sur disque (marqueur
  `False` dans `const_mul_cache.json`, rétrocompatible). Sur une spec
  dense (12 instructions, 8 constantes), les passes suivantes tombent de
  **17,3 s à ~75 ms** (~230×) sans AUCUNE perte de qualité (coût 4
  conservé) ; la reprise cross-process (CLI/CI répétés) est instantanée.
- Le repli Python `_shortest_chain` est sauté quand le BFS Rust a déjà
  tranché définitivement (même ordre d'exploration, budget 300k < 2M —
  il ne pouvait que répéter le verdict) : froid 19,7 s → 8,6 s (~2,3×).
- `warmup` élargi : pré-résout en parallèle toutes les constantes de la
  spec (les mul littéraux d'abord), pas seulement celles sous un mul —
  la saturation e-graph crée des mul par factorisation bien au-delà.
- `optimize_ir` lance aussi le warmup (playground, tests, outils directs).

## v25.1.0 — Vitesse & confort

- Pré-résolution PARALLÈLE des chaînes const-mul (`const_mul.warmup`) :
  les constantes multiplicatives distinctes d'une spec sont résolues en
  threads au démarrage de `optimize` et mémorisées dans le cache V23 —
  l'e-graph consomme ensuite le mémo processus (0 subprocess Rust
  redondant sur constantes déjà vues).
- Le cache const-mul V23 est désormais réellement consulté par l'e-graph
  (`_union_const_mul_chain`) : `optimize_ir` répété (scans multi-blocs,
  playground, CI) ne re-lance plus les BFS déjà résolus.
- CLI : `--version` et exemples rapides dans `--help`.

## v25.0.1

- Routage oracle : le chemin arithmétique exact `const_div` (jamais
  Bitwuzla) s'applique aussi aux candidats `mulhu` rejoués par l'e-graph
  et aux specs contenant `udiv`/`urem` ; `verify_candidate` borne son
  timeout SMT à `min(smt_time_budget, 20)` et laisse passer au juge final
  Lean 4 les candidats sur lesquels Bitwuzla rend UNKNOWN/TIMEOUT
  (fail-closed conservé).
- `mem_vec` : constante entière littérale acceptée en 2e opérande des
  groupes scalaires (fusion splat `add x, 45`).

## v25.0.0 — « Next-Gen Verified Superoptimizer »

- Sortie de la v25.0.0 (fin de l'alpha) : division/modulo par constante
  (Granlund–Montgomery), extraction e-graph exacte par coût DAG désormais
  descendante et mémoïsée (branchement uniquement sur les e-classes
  atteintes depuis la racine — plus d'épuisement de budget d'états sur les
  expressions composées), coalescing mémoire SLP multi-groupes dans une
  même fonction (plusieurs groupes par opcode, spans sans chevauchement),
  `cargo-aegis`, GitHub Action réutilisable, playground web temps réel.

## v24.1.0 — Solid Gold Edition

- Les preuves Lean 4 sur DAG partagé émettent désormais des `let`-bindings
  au lieu de substitutions dupliquées exponentiellement (temps `bv_decide`
  de `mul_315` ramené de ~71 s à quelques secondes).
- Collision de noms de registres SSA corrigée lors de la fusion SLP de deux
  pointeurs distincts (`--vectorize-mem` réécrit maintenant des fichiers
  `.ll` entiers, `define void` inclus).
- Chemin rapide de preuve `logic` étendu de 128 à 256/512 bits (contrôle
  différentiel puis Lean `bv_decide` direct, sans la lenteur de Bitwuzla aux
  grandes largeurs).
- Déblocage RAM/CPU : `SEEN_BITS_MAX` porté de 22 à 30 dans le moteur Rust
  (`AtomicSeenTable` jusqu'à 1 milliard de slots ≈ 8 Go), taille de la table
  `seen` bornée par le budget de nœuds, et `--retry-noseen` autorisé à gros
  budget de nœuds.
- Nouveaux profils de puissance matérielle :
  `--profile {eco,balanced,max,extreme}` avec surcharges
  `--max-ram-mb/--node-budget/--smt-budget` (détection matérielle sans
  dépendance, télémétrie traduite).
- Mine d'or formelle Lean 4 optionnelle : `--lean-db` (strictement opt-in,
  désactivé par défaut) propose des identités BitVec canoniques issues de la
  stdlib Lean 4 / `lean-mlir` / *Hacker's Delight* — les candidats ne sont
  jamais crus : ils sont intégralement re-vérifiés par la chaîne d'oracles ;
  `--sync-lean-db` importe des packs JSON externes à la demande.

## v24.0.0

- Classement par coût matériel réel via `llvm-mca` (`--mca-cpu`, fail-soft).
- Largeurs vectorielles 256 (AVX2) et 512 (AVX-512) prouvées par Lean 4
  `BitVec 256/512` avant toute émission d'intrinsics (fail-closed).
- Coalescing mémoire SLP scalaire→`<4 x i32>` (`--vectorize-mem`, noyau
  certifié Lean 4).
- `const_mul` récursif dans la saturation de l'e-graph (expressions composées
  comme `(x*45)+(y*73)`).
- Moteur Rust multi-thread (`--threads`), banque de contre-exemples Lean
  (`cex_bank.json`), preuve multi-largeur en lot (`--prove-all-widths`).
- Redirection dynamique de compatibilité `v13.*` (22 shims statiques
  supprimés).

## v23.0.0

- Réécriture IR in-place certifiée (`--rewrite-ir`).
- Cache persistant des chaînes `const_mul`.
- Preuve rapide 128-bit `logic` (contrôle différentiel puis Lean `bv_decide`
  directement).
- Prune rapide du moteur Rust multi-largeur, gestion corrigée des feuilles
  constantes `lut3`.

## v22.2.0

- Correctifs critiques issus des benchmarks (arbres `lut3`
  multi-instructions, encodage de localisation SMT à `m=2`).
- `--fast` par défaut dans l'UI, diagnostiqueur d'échec actionnable,
  encadré bilingue aligné.

## v17 — V23

- Outil généraliste de recherche (superoptimiseur certifié Lean 4) : aucun
  raccourci codé en dur par nom de benchmark, découverte from scratch,
  pool de workers persistant, avortement précoce par lane, seen adaptatif,
  redondance exacte, CEGIS tiède côté SMT, cache thread-safe, SIMD 128
  (sous-ensemble strict `vadd32`/`vsub32`/`vxor128`/`vshl32`/`vpshufb`),
  gate CI `ci_smoke.py` sur cibles inédites.
