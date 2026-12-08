# Aegis-bv — Superoptimiseur BitVec multi-largeur certifié Lean 4 (V19)

[![CI](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml/badge.svg)](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)

Pipeline CEGIS qui **découvre from scratch** des candidats optimisés et les
**certifie** en Lean 4 v4.28.0 : `bv_decide` natif + audit `#print axioms` en
liste blanche. Zéro Mathlib, zéro `sorry`.

## Ce qui est prouvé — et ce qui ne l'est pas
1. **Candidat trouvé** — recherche bornée. *Rien n'est prouvé à ce stade.*
2. **Équivalence prouvée** — Bitwuzla (UNSAT) puis Lean `bv_decide`, pour
   TOUTES les entrées de la largeur choisie. `--demanded` n'affaiblit jamais
   la preuve (garde known-bits sonore des deux côtés).
3. **Minimalité** — NON établie en général (budgets/timeouts).

Coût : Mul=5, reste=1 — modèle ABSTRAIT, pas des cycles CPU.

## Moteur & innovations (V18 « Hyperion » → V19)
- **Moteur Rust** : évaluation 16 lanes L1 d'abord, coupe registre mort,
  ordre canonique des instructions indépendantes, neutres/absorbants sonores,
  cancels étendu (double négation, shifts fusionnables), **table de dédup
  partagée lock-free** (AtomicU64), known-bits Mul étendus, `-O3 + LTO fat +
  panic=abort`. Coupes exactes ; seen = dédup heuristique (statut honnête).
- **E-graph** : identités Hacker's Delight sonores (isolate-lsb, factorisation
  de masque, différence bit-à-bit, moyenne-floor). *Rigueur : l'identité
  « floor ↔ (x|y)-((x^y)>>1) » est fausse (ceil) — non ajoutée.*
- **SMT** : ordre strict des constantes magiques libres (symétrie K! éliminée).
- **Ergonomie** : auto-PATH Rust/Lean, menu enrichi (largeur, free-consts,
  demanded auto, scan), packaging `pip install -e .` (`aegis-bv`, `aegis-menu`).
- **Nomenclature** : `aegis_bv/`, `menu.py`, `colab_setup.py`, `boot.py` ;
  alias de compatibilité `v13/`, `menu_v13.py`, … pour les tests historiques.

## Installation
```bash
pip install -e .            # package aegis_bv + points d'entrée
aegis-bv --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
aegis-menu
```

## Test rapide — UNE commande (Colab)
```python
!curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py
```

## Oracles
1. Test différentiel (base + aléatoire + CEX).︄
2. Équivalence symbolique Bitwuzla QF_BV — UNSAT = preuve.
3. Lean 4 `bv_decide` — théorème + audit `#print axioms`.︍

Codes retour CLI : 0 artefact écrit+revérifié ; 2 échec (ne prouve PAS
l'optimalité) ; 3 incohérence de coût ;︍ 4 re-vérification Lean échouée.

Voir [`aegis_bv/README.md`](aegis_bv/README.md) pour l'architecture complète.︍
