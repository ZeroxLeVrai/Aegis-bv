# 0.6.5

Roadmap fail-closed des cinq horizons de recherche. Tous les chantiers sont
**PLANNED** : ce document ne revendique aucune implémentation, aucune
mesure de performance et aucun statut de preuve nouveau.

## Invariants non négociables

1. **TCB inchangé.** Les futurs générateurs ne modifient ni `bv_decide`, ni
   `toNat + omega`, ni l'audit `#print axioms`.
2. **Spécification originale conservée.** Chaque transformation reste un
   candidat revérifié contre la spécification IR d'origine.
3. **Preuves et différentiels obligatoires.** Aucun gain de coût ne dispense
   des tests différentiels, des oracles et d'une preuve Lean 4 effective.
4. **Refus explicite.** Les sémantiques non modélisées restent refusées au
   lieu d'être approximées silencieusement.

## Horizon 1 — Mémoire mutable, aliasing & boucles générales

- **Modèle mémoire complet (Separation Logic / tableaux symboliques)** :
  passer de la lecture noalias de `upstream.py` à une modélisation formelle
  des écritures `store`, des buffers mutables et des pointeurs potentiellement
  aliasés dans Lean 4, sur le modèle d'Alive2.
- **Boucles bornées et invariants inductifs** : optimiser les boucles `for` /
  `while` avec écritures mémoire en synthétisant des invariants de boucle
  vérifiés par induction dans Lean 4.
- **SROA et vectorisation inter-blocs** : étendre le coalescing SLP de
  `mem_vec.py` aux boucles déroulables, avec preuve d'absence de chevauchement
  d'adresses.

## Horizon 2 — Flottants IEEE-754 & arithmétique mixte

- **Sémantique bit-précise IEEE-754 (Float32 / Float64)** : modéliser les
  arrondis, NaN, `-0.0` et Inf dans l'IR et dans Lean 4 pour les calculs
  physiques et shaders, sans supposer `-ffast-math`.
- **Mode `--fast-math` certifié sous hypothèses** : générer des théorèmes
  conditionnels (`h_no_nan`, `h_finite`) prouvant que des réécritures comme
  `x * 0.5` ou `fma` sont exactes sur un domaine borné.
- **Conversions int ↔ float rapides** : synthétiser et prouver les astuces
  bit-à-bit sur exposants/mantisses, par exemple fast inverse square root ou
  floor/ceil sans branchement.

## Horizon 3 — SIMD massif & permutations inter-voies

- **Synthèse de shuffles complexes (lane-crossing)** : dépasser les masques
  `vpshufb` 128 bits actuels pour synthétiser des réseaux complets AVX2
  (`vpermd`, `vperm2i128`), AVX-512 (`vpermi2d`, masques `k0`..`k7`) et ARM
  SVE/NEON, avec une couverture des intrinsèques matériels visée.
- **Co-optimisation Gather / Scatter** : détecter les motifs d'accès mémoire
  stridés ou indexés et les abaisser en instructions vectorielles matérielles
  certifiées.

## Horizon 4 — Synthèse algébrique avancée & solveurs hybrides

- **Bases de Gröbner sur anneaux modulaires** \(\mathbb{Z}/2^w\mathbb{Z}\) :
  explorer l'algèbre commutative exacte combinée aux solveurs SAT pour les
  cas denses comme `fmix64` et les multiplications 64 bits, sans approximation.
- **Certificats LRAT / DRAT externes vérifiés** : exporter les preuves des
  solveurs SAT externes (Kissat, CaDiCaL du portfolio) au format LRAT et les
  re-vérifier dans Lean 4, sans affaiblir l'audit des axiomes.
- **Guidage par IA locale sous contrat TCB** : utiliser un modèle léger
  entraîné sur les traces d'e-graphs pour proposer des esquisses, chaque
  proposition restant intégralement filtrée par Lean 4.

## Horizon 5 — Backends machine natifs & co-design silicium

- **Jumeau micro-architectural cycle-exact** : remplacer les latences
  approximatives de `uarch_twin.py` par un modèle d'ordonnancement de ports et
  de pression de registres intégré au branch-and-bound Rust
  (`egraph_extract.rs`), comme le fait SLOTHY sur l'assembleur.
- **Émission directe d'assembleur certifié (x86-64, ARM64, RISC-V)** : descendre
  jusqu'au code machine en prouvant que l'allocation de registres et
  l'ordonnancement préservent la sémantique de l'IR, dans l'esprit de CompCert.

## Récapitulatif de la trajectoire

| Horizon | Cible scientifique | Verrou levé |
|---|---|---|
| Horizon 1 | Mémoire mutable (`store`) & boucles | Optimisation de fonctions complètes avec tableaux |
| Horizon 2 | Flottants IEEE-754 & fma | Moteurs physiques, 3D, calcul scientifique |
| Horizon 3 | SIMD massif & lane-crossing shuffles | Dépassement complet de Minotaur |
| Horizon 4 | Bases de Gröbner + LRAT dans Lean 4 | Franchissement du mur SMT 64 bits (`fmix64`) |
| Horizon 5 | Assembleur natif & ordonnancement cycle-exact | Fusion Aegis-bv + SLOTHY + CompCert |
