# 0.6.8 — chantiers certifiés, mesures réelles et limites explicites

Cette roadmap suit les quatre chantiers techniques demandés pour 0.6.8. Les
statuts décrivent uniquement le code et les preuves réellement présents dans
cette PR. `IMPLEMENTED` ne vaut pas validation externe ou calibration silicium.

## Invariants non négociables

- Lean 4 `bv_decide`/`omega` et l'audit `#print axioms` restent la chaîne finale.
- Aucun `sorry`, `native_decide`, axiome ajouté ou statut `PROVED` inventé.
- Un diagnostic ne change jamais un verdict. Une fonction non prouvée n'est
  ni une optimisation ni une régression prouvée.
- Les mesures de temps et de ports sont distinguées des coûts IR analytiques.
- La revue par les pairs et l'adoption externe restent `PLANNED` : elles ne
  peuvent pas être décrétées par ce dépôt.

## 1. IEEE-754 de bout en bout — PARTIAL

### Livré dans 0.6.7 et conservé

- `ieee754.py` fournit une référence binary32/binary64 pour `add`, `sub`,
  `mul`, `div`, `sqrt`, `hypot` et `fma`, avec rationnels exacts et arrondi
  unique au pair le plus proche.
- Le parseur AST reconnaît les types `float`/`double` et les opérations
  flottantes, mais ce reconnaissance ne constitue pas un front-end certifié.

### Frontière restante — non revendiquée comme IMPLEMENTED

- Relier `fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt` et `fma` du LLVM IR à une
  sémantique IR flottante commune.
- Produire une réécriture et son théorème Lean 4 bit-précis, avec audit
  `#print axioms` réel pour binary32 et binary64. Lean 4.28 expose les
  opérations `Float` comme `opaque` dans le kernel et ne fournit pas de lemmes
  IEEE-754 prêts à l'emploi ; cette frontière doit être comblée par un modèle
  et des lemmes propres, pas par une tactique supposée.
- Couvrir les NaN, infinis, zéros signés, sous-normaux et les flags LLVM.
- Ajouter une synthèse de réécriture effectivement utilisée par le pipeline.

**Critère de passage à IMPLEMENTED :** un exemple LLVM `fadd/fmul/fma` complet
passe parseur → IR → réécriture → preuve Lean 4 → audit des axiomes, avec un
test négatif qui refuse toute entrée non modelingée. Tant que ce chaîne n'existe
pas, le noyau Python reste une référence de test, pas une brique certifiée.

## 2. Mémoire mutable et boucles bornées — PARTIAL

### Livré

- `mem_sym.py` conserve le modèle store/load, la non-aliasing et les refus
  conservateurs pour les indices/types/flags incompatibles.
- Le certificat Lean existant prouve les identités store/load et non-alias du
  modèle mémoire de base.

### Frontière restante — non revendiquée comme IMPLEMENTED

- Modéliser des buffers mutables bornés et des boucles avec accumulation
  inductive dans Lean 4.
- Parser et optimiser une boucle complète lisant/écrivant un `uint8_t *`, par
  exemple CRC32 ou la boucle principale de xxHash.
- Prouver les invariants de boucle par induction et conserver les preconditions
  d'aliasing et de bornage dans le théorème.

**Critère de passage à IMPLEMENTED :** une boucle CRC32/xxHash bornée passe le
front-end, produit une réécriture et une preuve Lean d'induction avec audit des
axiomes. Les boucles à borne dynamique et les alias inconnus restent refusés.

## 3. uops.info et modèle micro-architectural — PARTIAL

### IMPLEMENTED dans cette PR

- `aegis_bv/uops_info.py` parse le XML réel `instructions.xml` avec flux
  `ElementTree`, date, mesures matérielles, IACA, latence, débit, uops, ports,
  opérandes et mnemonics fusions.
- `lookup_uops` refuse les largeurs incompatibles et ne retourne pas de mesure
  IACA lorsqu'une mesure matérielle est demandée.
- `uarch_twin.load_uops_info()` active ces données ; `op_uarch_cost()` fournit
  un débit ou une latence mesurée au chemin heuristique existant.
- `egraph._uarch_costs()` transmet ce coût à l'extracteur Rust via le protocole
  `--uarch-extract` déjà existant. Le modèle analytique reste le défaut sans
  XML chargé.
- Tests sur fixture XML et validation sur le XML réel uops.info du 2026-03-29.

### Frontière restante — non revendiquée comme IMPLEMENTED

- Modéliser la saturation simultanée des ports dans le Branch-and-Bound Rust.
- Valider chaque réécriture sur Zen 4, Golden Cove ou Apple M4 avec des mesures
  physiques reproductibles.
- Les données uops.info ne sont pas une mesure locale du silicium et les ports
  absents ne sont pas inventés.

## 4. Harnais de corpus industriel reproductible — PARTIAL

### IMPLEMENTED dans cette PR

- `benchmarks/corpus_suite.py` accepte des fichiers ou répertoires `.ll`/`.c`,
  compile les sources C avec Clang et réutilise l'extraction et le pipeline de
  preuve existants.
- Le rapport JSON/Markdown distingue fonctions candidates, blocs prouvés,
  blocs non prouvés et régressions de coût **parmi les preuves réelles**.
- `run_aegis_bench()` exécute le binaire sans shell et lit son JSON.
- `compare_benchmarks()` compare deux documents aegis_bench baseline/candidate
  et calcule `gain_ns = baseline_median_ns - candidate_median_ns` uniquement
  lorsque les deux médianes existent.
- Sans les deux JSON, le rapport marque les gains ns `UNAVAILABLE` au lieu
d'inventer une amélioration.

### Frontière restante — non revendiquée comme IMPLEMENTED

- Générer automatiquement les binaires baseline et optimisés à chronométrer.
- Compiler 100 % de LLVM Test Suite ou SPEC CPU 2017 sous licence et publier
  le taux exact de fonctions optimisées.
- Mesurer SQLite, Zstd et Linux kernel avec zéro régression démontrée.
- Les chiffres SPEC propriétaires ne sont pas publiés sans licence.

## 5. Revue par les pairs et adoption externe — PLANNED

- Contributions à LLVM InstCombine, Cranelift ou Lean 4.
- Plugin officiel ou backend utilisé par des développeurs tiers.
- Ces éléments nécessitent une revue et une adoption externes ; aucune PR ne
  peut les déclarer accomplis unilatéralement.

## Validation de cette PR

- Suite complète locale : **1392 tests, OK (62 skips)**.
- Tests ciblés `test_uops_info`, `test_omega_uarch_twin`, `test_v066_uarch` et
  `test_corpus_suite`.
- Certificat Lean 4.28 du modèle mémoire existant : `OK` avec audit des axiomes.
- Parseur vérifié sur le XML uops.info réel de 142 716 664 octets, date
  `2026-03-29`, 217 530 enregistrements ; les lookups `ADD`, `XOR` et
  `VPADDD` ZEN4 retournent des mesures matérielles, pas des estimations IACA.
- Harnais exécuté avec le vrai binaire aegis_bench : 8 kernels lus et deux
  JSON baseline/candidate comparés ; les différences de bruit sont rapportées,
  pas masquées.
- La suite Lean/Bitwuzla complète reste à exécuter avant tout merge ; aucun gain
  industriel n'est revendiqué sans rapport mesuré.
