# 0.6.7 — cap ambitieux : mémoire, IEEE-754, SIMD et calcul certifié

Cette roadmap fixe un cap large sans transformer une intention en preuve.
Les statuts sont **IMPLEMENTED** (livré dans cette PR), **PARTIAL** (base réelle,
frontière restante) et **PLANNED** (aucun comportement revendiqué).

## Invariants non négociables

- Lean 4 `bv_decide`/`omega` et l'audit `#print axioms` restent la chaîne finale.
- Aucun oracle, aucune sémantique et aucun statut `PROVED` ne sont affaiblis.
- Toute réécriture reste fail-closed : absence de Lean, de Bitwuzla ou de preuve
  signifie refus ou diagnostics honnêtes, jamais un statut inventé.
- Les kernels Rust sont mesurés avant remplacement ; les replis Python restent
  disponibles. Aucun merge sans validation utilisateur.

## Horizon 1 — Mémoire mutable, aliasing et boucles

- **IMPLEMENTED — indices symboliques typés.** `mem_sym.py` peut forwarder un
  store vers un load ou élimer une lecture redondante lorsque deux GEP ont la
  même base, le même indice SSA typé, le même type et les mêmes flags. Les indices
  différents, les types incompatibles et les franchissements de blocs sont refusés.
- **PARTIAL — lecture noalias existante.** Les loads `noalias` à indices constants
  ou symboliques identiques restent levés par `upstream.py` dans le sous-ensemble
  scalaires supporté.
- **PLANNED — mémoire mutable complète.** Modélisation Lean 4 des stores, buffers
  mutables, aliasing arbitraire et invariants inductifs de boucles, sur le modèle
  de Separated Logic ou d'Alive2.
- **PLANNED — SROA et vectorisation inter-blocs.** Extension sûre au-delà des
  blocs simples, avec absence de chevauchement prouvée.

## Horizon 2 — IEEE-754 et arithmétique mixte

- **IMPLEMENTED — noyau de référence étendu.** `ieee754.py` fournit `sub`, `div`,
  `sqrt` et `hypot` pour binary32/binary64 avec rationnels exacts, arrondi unique au pair
  le plus proche, sous-normaux, zéros signés, infinis et NaN. Les tests couvrent
  les cas spéciaux, les points milieu et des échantillons différentiels Python.
- **PARTIAL — référence, pas front-end certifié.** Ce noyau ne prouve pas à lui
  seul une réécriture IR et ne change aucun verdict.
- **PLANNED — front-end Lean 4 bit-précis.** Raisonnement sur les arrondis, NaN,
  `-0.0` et infinis dans l'IR et les théorèmes Lean 4.
- **PLANNED — mode `--fast-math` conditionnel.** Théorèmes conditionnels sur un
  domaine borné, conversions int↔float et synthèse FMA certifiée.

## Horizon 3 — SIMD massif et permutations inter-voies

- **IMPLEMENTED — canonicalisation `vperm32`.** Les bits de remplissage sont
  normalisés une seule fois dans `ir.py` et réutilisés par les émetteurs C/Rust.
  Les 256 masques 128 bits sont testés exhaustivement, avec des samples
  lane-crossing 256/512 et les intrinsèques natifs correspondants.
- **PARTIAL — permutations à une source.** Les largeurs 128/256/512 et les masques
  constants supportés restent soumis aux preuves Lean en amont de l'export.
- **PLANNED — shuffles à deux sources et gather/scatter.** Synthèse de
  `vpermi2d`/réseaux AVX-512 complets, SVE/NEON et accès stridés certifiés.

## Horizon 4 — Algèbre modulaire et performance mesurée

- **BASE EXISTANTE — AC, worker Rust et uarch.** Le hash-consing AC, le worker
  persistant et les fusions `shl/add` de 0.6.6 restent la base de performance.
- **IMPLEMENTED — fusion AC au rebuild.** `EGraph._merge_ac_classes` unionise les
  classes déjà présentes dont les signatures AC deviennent identiques après
  normalisation, avec garde anti-cycle et test de non-régression.
- **PLANNED — bases de Gröbner et certificats LRAT/DRAT.** Remplacement progressif
  du bit-blasting sur les multiplications denses, avec ré-vérification Lean 4.
- **PLANNED — guidage micro-architectural cycle-exact.** Intégration du modèle de
  ports/ordonnancement dans l'extracteur, sans faire du modèle un oracle.

## Horizon 5 — Backends natifs et adoption industrielle

- **PLANNED — assembleur certifié et co-design silicium.** Émission x86-64/ARM64/
  RISC-V avec preuve de préservation de la sémantique et allocation cycle-exacte.
- **PLANNED — plugin natif et binaires proof-carrying.** Intégration clang/GCC/
  Cranelift et format de preuve embarqué pour systèmes critiques.

## Livrables de cette PR

1. `docs/ROADMAP-0.6.7.md` et statuts explicites.
2. Forwarding mémoire à indices symboliques typés identiques avec refus conservateurs.
3. `sub`, `div`, `sqrt` et `hypot` IEEE-754 exacts avec tests différentiels.
4. Fusion des classes AC existantes au rebuild avec garde anti-cycle.
5. Canonicalisation `vperm32` partagée et tests SIMD exhaustifs/échantillonnés.
6. Version, README, README.fr et CHANGELOG alignés sur `0.6.7`.

Les horizons `PLANNED` ne doivent pas être présentés comme des fonctionnalités
livrées dans les notes de release ou les diagnostics.
