# Changelog

Historique des versions. La version courante est documentée dans
[README.md](README.md) / [README.fr.md](README.fr.md).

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
