# Roadmap 0.5.6 — vitesse, fiabilité, options

Fil conducteur : garder l'invariant fail-closed tel quel (aucun statut
`OK`/`PROVED` sans preuve Lean + audit `#print axioms`, refus jamais
masqués) et rendre l'outil **plus rapide, plus fidèle, plus complet** —
sans promettre le hors-périmètre (boucles, mémoire, appels restent hors
subset acyclique ; le traqueur de refus les liste, c'est sa fonction).

## P0 — cœur de la 0.5.6

### 1. Masquage iN fidèle (la dette « largeur », #71)
Le garde actuel **refuse** toute opération scalaire `iN ≠ i64` (correct :
`mul i32` était abaissé sans masque, preuve sur un autre programme).
La vraie solution : re-miroir exact de chaque op i8/i16/i32/i128 en
64 bits + masques constants (`and` avec `2^w - 1` aux points de
débordement), chaque étape restant prouvée par Lean comme aujourd'hui.
Conversion du garde en implémentation catégorie par catégorie :
`add/sub/and/or/xor` d'abord (trivial), `mul/shl/lshr/ashr` ensuite,
`icmp` (zéro-étendu : comparaison 64 bits ≡ 32 bits une fois masqué),
`udiv/urem` en dernier.
**Jalon** : les anciens essais i32 (ChaCha quart-de-tour, fmix32,
xxh32) passent de rejet « largeur » à candidats prouvés ou refus
honnêtes — plus aucun refus silencieux, plus aucune non-fidélité.

### 2. `spec_extract --jobs N`
Chaque bloc pur est indépendant : parallélisation quasi-linéaire des
preuves (le banc CLI a déjà `--jobs`, #64 — généraliser). Lean tourne
en subprocess : N workers = N preuves concurrentes, plafonné par
`--profile`.

### 3. Cache de preuves pour `--prove`
Le cache existe côté CLI (`CACHED_EXHAUSTIVE`) ; l'étendre à
`spec_extract --cache` (clé = hash du théorème Lean + version du
pipeline). Reruns de corpus inchangés : classification instantanée,
preuves rejouées en secondes au lieu de minutes.

### 4. Banc ouvert « Aegis-bench » v0 (Rust)
SPEC CPU 2017 est **propriétaire** : sans licence, aucun chiffre SPEC
publiable — c'est le trou dans le post Reddit. Solution honnête : notre
propre banc, en Rust (criterion), protocole publié, artefacts reproductibles :
- kernels réels à licence permissive (BLAKE3, xxHash, SpookyHash,
  base64, CRC32 hardware/software…) + le corpus synthétique 0.5.5 ;
- mesure **temps réel** (le coût statique actuel ne prédit pas la
  performance, leçon llvm-mca) ET coût statique pour comparaison ;
- sorties JSON + Markdown, même format que le rapport SPEC ;
- Rust : un seul binaire, cross-platform x86_64/ARM64/RISC-V, zéro
  friction pour la communauté.

## P1 — fiabilité et matériau

- **Golden verdicts** : fixture JSON des verdicts par corpus ; la CI
  échoue si un statut change sans justification (anti-régression des
  refus — le traqueur devient testable).
- **Job CI RISC-V** (qemu-riscv64) : le cœur est IR-level, le modèle de
  coût uarch est optionnel — RISC-V coûte un runner, pas une réécriture.
  Différenciation matérielle que les superoptimiseurs x86-centrés n'ont pas.
- **Fuzz IR** : générateur aléatoire de blocs i64 bien formés →
  differential interne (moteur Rust vs e-graph) ; un seul verdict
  `PROVED` sans preuve = bug bloquant.
- **Traqueur : filtre du bruit** — ne pas afficher les causes de skip du
  frontend pour les fonctions déjà rejetées à la classification (bruit
  constaté au run 49651100800).
- **Profils unifiés** : `--profile`, `--jobs`, `--timeout` documentés
  dans un seul endroit (README + `--help` homogènes).

## P2 — options attendues par la communauté

- `--out-dir` : livrables d'un run regroupés (`.ll` réécrit in-place
  (V23) + `.lean` + preuve + rapport + JSON).
- **Schéma JSON versionné** (bump explicite, validation des sorties) —
  consommable par des scripts tiers sans surprise.
- `--format csv|sarif` : intégration dashboards CI tiers.
- Publication du rapport en commentaire de PR via `action.yml` (le
  squelette existe ; ajouter le mode PR-comment opt-in).
- Mode serveur local (API REST) : soumettre un `.ll`, récupérer un
  rapport — pour intégrations IDE/CI sans dépendre du CLI.

## Non-objectifs 0.5.6 (refus assumés, listés par le traqueur)

Boucles, mémoire (`load`/`store`), appels inter-procéduraux,
auto-vectorisation. Ces refus sont la promesse du projet : chaque
extension passe d'abord par une sémantique fidèle + preuve, jamais par
un abaissage silencieux (leçon du garde « largeur », #71).
