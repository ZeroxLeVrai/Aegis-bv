# 0.6.8 — finalisation certifiée, mesures réelles et limites explicites

Cette roadmap décrit uniquement le code et les preuves réellement présents dans
cette PR. `IMPLEMENTED` ne vaut pas validation externe ou calibration silicium.
Les statuts sont scoped : un sous-ensemble prouvé ne rend pas le chantier
complet `IMPLEMENTED`.

## Invariants non négociables

- Lean 4 `bv_decide`/`omega` et l'audit `#print axioms` restent la chaîne finale.
- Aucun `sorry`, `native_decide`, axiome ajouté ou statut `PROVED` inventé.
- Un diagnostic ne change jamais un verdict. Une fonction non prouvée n'est
  ni une optimisation ni une régression prouvée.
- Les mesures de temps et de ports sont distinguées des coûts IR analytiques.
- La revue par les pairs et l'adoption externe restent `PLANNED`.

## 1. IEEE-754 — PARTIAL, avec sous-ensembles IMPLEMENTED

### IMPLEMENTED dans cette finalisation

- `llvm.fabs`, `fneg` unaire et `llvm.copysign` sont abaissés en bitcasts et
  opérations entières pour binary16, binary32 et binary64.
- `aegis_bv/ieee754_lean.py` construit une référence pure BitVec avec les champs
  `sign`, `exp` et `mant`, puis prouve les abaissements génériques par
  `bv_decide` et audit `#print axioms`.
- Les cas constants normaux `fadd`/`fmul` binary16/binary32 sont acceptés
  uniquement lorsque le résultat est exactement représentable sans arrondi.
  Le modèle Python est comparé à la référence IEEE indépendante et chaque cas
  réécrit a son théorème Lean concret avec audit des axiomes.
- Les cas avec NaN, infinis, zéros, sous-normaux, exposants incompatibles ou
  arrondi nécessaire ne sont pas réécrits. Les constantes décimales doivent
  être exactement représentables dans le format cible ; les flags non
  supportés et les formes décimales non exactes sont refusés.

### Frontière restante — non revendiquée comme IMPLEMENTED

- Le front-end complet pour opérandes variables `fadd/fsub/fmul/fdiv/fsqrt/fma`
  et la couverture complète des flags LLVM restent `PARTIAL`.
- Aucun théorème IEEE général binary32/binary64 n'est revendiqué à partir des
  cas constants ou des intrinsèques bit à bit.

**Critère de passage du chantier complet à IMPLEMENTED :** une chaîne variable
LLVM → IR → réécriture → théorème Lean bit-précis → audit des axiomes, avec
refus des entrées non modélisées et couverture des cas spéciaux.

## 2. Mémoire mutable et boucles bornées — PARTIAL, avec motif canonique IMPLEMENTED

### IMPLEMENTED dans cette finalisation

- `aegis_bv/mem_loops.py` reconnaît un motif canonique à trois blocs, un compteur,
  un GEP `inbounds`, un load/store de 8 ou 32 bits et un pas pur à constante.
- Les itérations sont bornées à 4–16 et le chemin transformé doit porter une
  garde `len == N`; sans cette preuve de borne, la boucle reste intacte.
- Le buffer est modélisé en Lean par un `BitVec` d'exactement N éléments. Le
  certificat prouve l'égalité entre la récurrence à indice variable et le
  déroulage à indices constants, avec `#print axioms`.
- Les indices constants permettent au forwarding `memory_candidates` existant
  de réutiliser les stores des itérations précédentes après déroulage. Les
  flags arithmétiques/GEP et les métadonnées sont refusés plutôt que ignorés.

### Frontière restante — non revendiquée comme IMPLEMENTED

- Les boucles CRC32/xxHash complètes, les alias inconnus, les bornes dynamiques
  et les invariants d'induction généraux restent `PARTIAL`.
- Le modèle certifié est un buffer d'éléments borné, pas une preuve pour toute
  mémoire mutable ou tout programme lisant/écrivant un `uint8_t *` arbitraire.

**Critère de passage du chantier complet à IMPLEMENTED :** une boucle CRC32 ou
xxHash bornée passe le front-end, produit une réécriture et une preuve
Lean d'induction avec audit des axiomes.

## 3. uops.info et modèle micro-architectural — PARTIAL

### IMPLEMENTED

- `aegis_bv/uops_info.py` importe le XML réel avec distinction matériel/IACA,
  latence, débit, uops, ports, opérandes et largeurs.
- `--uarch-xml CHEMIN` est disponible dans `cli.py` et `opt_aegis.py`; un chemin
  absent, un XML invalide ou un XML sans mesure produit `UNAVAILABLE`.
- Les coûts sont transportés en milli-unités entières. Le kernel Rust
  `--uarch-extract` calcule une pression de port sur les e-nœuds accessibles et
  ajoute une pénalité déterministe aux nœuds partageant un port.
- Le repli Python utilise les mêmes coûts ajustés; le test différentiel
  Python/Rust vérifie l'arbre extrait, pas seulement le format du protocole.

### Frontière restante — non revendiquée comme IMPLEMENTED

- La pénalité est une heuristique de graphe, pas un ordonnanceur port-aware
  complet avec état de saturation simultanée dans le Branch-and-Bound.
- La validation physique sur Zen 4, Golden Cove ou Apple M4 reste `PARTIAL`.
- Les données uops.info ne sont pas une mesure locale du silicium.

## 4. Harnais de corpus industriel reproductible — PARTIAL

### IMPLEMENTED

- `benchmarks/corpus_suite.py` accepte des fichiers ou répertoires LLVM/C,
  compile les sources C avec Clang et réutilise l'extraction et les preuves.
- Les rapports JSON/Markdown distinguent fonctions candidates, blocs prouvés,
  blocs non prouvés et régressions de coût parmi les preuves effectives.
- `compare_benchmarks()` calcule `gain_ns` seulement avec deux médianes
  `aegis_bench` présentes; sinon le résultat est `UNAVAILABLE`.

### Frontière restante — non revendiquée comme IMPLEMENTED

- La génération automatique des binaires baseline/optimisés et la campagne
  complète LLVM Test Suite/SPEC/industrielle restent `PARTIAL`.
- Aucun gain SQLite, Zstd ou Linux kernel n'est revendiqué sans campagne mesurée.

## 5. Revue par les pairs et adoption externe — PLANNED

- Contributions à LLVM InstCombine, Cranelift ou Lean 4.
- Plugin officiel ou backend utilisé par des développeurs tiers.
- Ces éléments nécessitent une revue et une adoption externes.

## Validation de cette PR

- Suite complète avec Lean 4.28.0 et Bitwuzla 0.11.1 : **1415 tests, OK (4 skips)**.
- Tests IEEE-754, boucles mémoire bornées, CLI/ports et tests uarch historiques :
  **OK**, y compris les certificats Lean et le différentiel Python/Rust.
- `benchmarks/golden.py` : **verdicts dorés conformes**.
- `python3 aegis_bv/cli.py --version` : **Aegis-bv 0.6.8**.
- `py_compile` sur les sources et tests, et `git diff --check` : **OK**.
- La CI Lean 4/Bitwuzla reste requise avant tout merge; aucun gain industriel
  ou de silicium n'est revendiqué sans rapport mesuré.
