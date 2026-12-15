# ARM64 — Aegis-bv sur hôte ARM natif (Exynos 1580)

Statut mesuré en 0.5.3/0.5.4 sur un hôte ARM64 réel : Samsung Exynos 1580
(1× Cortex-X4 + 3× Cortex-A720 + 4× Cortex-A520), Ubuntu via proot,
8 threads détectés, Lean 4.28.0, rustc, Bitwuzla présents.

## Pourquoi c'est important

Le CI officiel tourne sur x86_64. Un hôte ARM64 exerce des chemins
différents : cible `llvm-mca` (aucune cible x86 installée → détection
CPU), règles du moteur Rust compilées pour aarch64, et préuves Lean
rejouées sur une machine 2,4–4,5× plus lente par cœur. Les bugs
platform-specific (voir historique 0.5.4 : `rustc E0061` inline,
failures de timing) ne sont visibles QUE sur ce type de run.

## Ce qui tourne (validé)

| Axe | Résultat ARM64 | Référence x86 CI |
|---|---|---|
| `div_0`..`div_7` (8 patterns) | 8/8 PROVED, coûts 6/9/12 identiques, ~43 s | 8/8 PROVED, 18 s |
| Démo mode 4 (mul73/mul45/isolate/udiv3) | 4/4 PROVED, ~85 s | 4/4 PROVED, 18,7 s |
| `uarch_twin` | 46/46 dont `TestParityNative` ARM64 | 46/46 |
| Tests uarch ARM (alias + parité) | 19/19 | — |
| Kernels Rust (`engine.rs`, `tcb_guard_kernel.rs`, `uarch_twin_kernel.rs`) | compilent nativement aarch64 | compilent (x86) |
| Suite cœur (sans Lean/Bitwuzla) | job CI `arm64-core` | job CI x86 |

## Détection CPU ARM (0.5.4)

Sur aarch64, `os.uname().machine` renvoie `aarch64` sans détail micro-
architectural. Depuis 0.5.4, `uarch_twin` lit `/proc/cpuinfo` (champ
`CPU part`) et mappe les cœurs Cortex vers la cible llvm-mca la plus
proche :

| CPU part | Cœur | Cible llvm-mca choisie |
|---|---|---|
| 0xd81 / 0xd8e | Cortex-X4 / X4 generic | `neoverse-v2` |
| 0xd4e | Cortex-A720 | `neoverse-v2` |
| 0xd80 | Cortex-A520 | `neoverse-v2` |
| 0xd4c | Cortex-A710 | `neoverse-n2` |
| 0xd42 / 0xd44 | Cortex-A78 / X1 | `neoverse-v1` / `generic` |
| 0xd0e / 0xd0a | Cortex-A76 / A73 | `neoverse-n1` |

Fail-soft : `/proc/cpuinfo` absent ou partie inconnue → `generic`
(comportement 0.5.3 conservé). Ces cibles sont des approximations de
classement (voir `ARCH_ALIASES`) — `uarch_twin` reste une heuristique
de comparaison, jamais un oracle de preuve.

## Alias d'architecture mobiles (0.5.4)

`arm64_cortex_a720`, `arm64_cortex_a520`, `arm64_cortex_x4` sont
résolus vers `arm64_neoverse_v2` (choix documenté — calibration
dédiée par cœur = chantier séparé ; précédent : Alder Lake →
Golden Cove).

## Job CI ARM64 (0.5.4)

`.github/workflows/ci.yml` ajoute un job `arm64-core` sur
`ubuntu-24.04-arm` (gratuit pour les dépôts publics) : rustc,
`pip install -e .`, `py_compile`, compilation native des 3 kernels
Rust, puis suite complète — Lean et Bitwuzla y sont absents, donc les
tests qui les exigent se sautent automatiquement (fail-soft, aucun
verdict de preuve sur ce job : les preuves restent certifiées par le
job x86 qui a les deux outils).

## Limitations connues sur ARM

- llvm-mca sur ARM : précision limitée pour les cibles « in-order »
  (Cortex-A520) — les ratios mesurés restent indicatifs.
- Preuves Lean : compter 2,4–4,5× le temps x86 par preuve (8/8 div_*
  ≈ 43 s, 4/4 démos ≈ 85 s sur Exynos 1580 vs 18 s en CI x86).
- `python3 -m venv` + proot : utiliser `pip install -e .` depuis le
  dépôt cloné ; les roues pré-compilées n'existent pas pour ce
  périmètre (le projet est 100 % stdlib, aucune compilation Python
  requise — seul le moteur Rust se compile, ~20 s à froid).
