# Erdos688 — Superoptimiseur BitVec multi-largeur certifié Lean 4 (V15 « Or Massif »)

Pipeline CEGIS généraliste qui **découvre from scratch** des candidats
optimisés (aucun raccourci codé en dur) et les **certifie** en Lean 4
v4.28.0 : `bv_decide` natif + audit `#print axioms` en liste blanche
(propext, Classical.choice, Quot.sound, Lean.ofReduceBool,
Lean.trustCompiler). Zéro Mathlib, zéro `sorry`.

## Ce qui est prouvé — et ce qui ne l'est pas

1. **Candidat trouvé** — recherche bornée (e-graph + règles apprises, Rust,
   SMT). *Rien n'est prouvé à ce stade.*
2. **Équivalence prouvée** — Bitwuzla QF_BV (UNSAT) puis Lean `bv_decide`,
   pour TOUTES les entrées de la largeur choisie. `--demanded` n'affaiblit
   jamais la preuve : le moteur n'accepte une égalité masquée que si les
   known-bits prouvent des zéros hors masque des deux côtés (garde sonore),
   et la chaîne complète re-prouve l'égalité pleine.
3. **Minimalité** — NON établie en général (budgets/coûts max/timeouts).

Coût : Mul=5, reste=1 — modèle ABSTRAIT, pas des cycles CPU.

## Nouveautés V15

- **Constantes magiques libres** (`--free-consts K`) : Bitwuzla synthétise
  les instructions ET la valeur exacte de K constantes 64 bits, puis Lean
  certifie la constante trouvée.
- **Demanded-Bits** (`--demanded 0xFF` ou `auto`, style google/souper) :
  hachage et égalité masqués avec garde known-bits — espace de recherche
  réduit sans jamais affaiblir la preuve.
- **Multi-largeur** `--width 8|16|32|64|128` + **SIMD 4×32** (`vadd32`,
  `vsub32`, `vxor128`, `vshl32`, `vpshufb` à masque constant), prouvés en
  Lean par tranches `BitVec.extractLsb'` / `++`. Le moteur Rust reste le
  chemin rapide 64 bits ; les autres largeurs passent par e-graph + SMT.
- **Règles auto-apprises** (style egglog) : chaque preuve Lean OK alimente
  `v13/.cache/learned_rules.json` (audit `lean_sha`) ; l'Étage 0 les rejoue
  en < 1 ms — candidats toujours re-vérifiés.
- **Scanner multi-blocs** `--scan-file programme.ll|.wat` : découpe les
  fichiers complets (boucles, load/store, plusieurs fonctions) en segments
  purs, optimise en parallèle, produit `Certified_Project.lean` + rapport
  JSON. Certificats PAR BLOC ; l'équivalence du fichier entier n'est pas
  revendiquée.
- **Brisure de symétrie SMT sonore** : opérandes commutatifs ordonnés
  (symétrie exacte) + ordre canonique sous garde « registre mort » (la
  version naive est anti-complète en SSA positionnel — corrigée et prouvée,
  cf. `smt_synth.py`).
- Frontends étendus : `icmp eq/ult/slt` + `select` en LLVM IR (typage i1
  suivi) et WAT (`i64.eq/lt_u/lt_s`, `select` à l'ordre WASM).
- `max_cost > 250` rejeté (`INVALID_SPEC`), URLs Colab corrigées.

## Test rapide — UNE seule commande (Colab)

```python
!curl -fsSL -o /tmp/v13boot.py https://raw.githubusercontent.com/ZeroxLeVrai/https-github.com-ZeroxLeVrai-Erdos688RUSTProjectAlpha/main/colab_boot.py && python /tmp/v13boot.py
