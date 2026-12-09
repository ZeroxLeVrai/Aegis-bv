# Aegis-bv

[Français](README.fr.md) — version française | [English](README.md)

[![CI](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml/badge.svg)](https://github.com/ZeroxLeVrai/Aegis-bv/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![Lean 4.28.0](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://lean-lang.org)

Aegis-bv est un superoptimiseur BitVec multi-largeur (8/16/32/64/128 bits)
certifié Lean 4. Le pipeline CEGIS **découvre from scratch** des candidats
optimisés et les **certifie** en Lean 4 v4.28.0 : `bv_decide` natif + audit
`#print axioms` en liste blanche. Zéro Mathlib, zéro `sorry`.

## Ce qui est prouvé — et ce qui ne l'est pas
1. **Candidat trouvé** — recherche bornée. *Rien n'est prouvé à ce stade.*
2. **Équivalence prouvée** — Bitwuzla (UNSAT) puis Lean `bv_decide`, pour
   TOUTES les entrées de la largeur choisie. `--demanded` n'affaiblit jamais
   la preuve (garde known-bits sonore des deux côtés).
3. **Minimalité** — NON établie en général (budgets/timeouts).
   `--prove-optimal` rapporte une optimalité **scopée à l'espace exploré**
   (`PROVED_OPTIMAL_IN_SPACE`), jamais une affirmation absolue.

Coût : Mul=5, reste=1 — modèle ABSTRAIT, pas des cycles CPU.

## Moteur & innovations
- **Moteur Rust** : évaluation 16 lanes L1 d'abord, coupe registre mort,
  ordre canonique des instructions indépendantes, neutres/absorbants
  sonores, cancels étendus, **table de dédup partagée lock-free**
  (AtomicU64), moteurs multi-largeur 8/16/32/128, chaînes const-mul
  natives (`--const-mul`), `-O3 + LTO fat + panic=abort`. Coupes exactes ;
  seen = dédup heuristique (statut honnête).
- **E-graph** : identités Hacker's Delight sonores (isolate-lsb,
  factorisation de masque, différence bit-à-bit, moyenne-floor), règles
  apprises, known-bits ; extraction avec partage des coûts DAG.
- **SMT** : ordre strict des constantes magiques libres (symétrie K!
  éliminée), watchdog Bitwuzla à worker persistant.
- **Juge Lean 4** : théorèmes `bv_decide`, preuve en lot avec repli
  dichotomique portable, théorèmes conditionnels (`nsw`/`nuw`/`exact`,
  diamants) sous `--ll-flags`.
- **Ergonomie** : auto-PATH Rust/Lean, menu interactif, mode `--fast`,
  export C99/Rust/SIMD fail-closed, packaging `pip install -e .`
  (`aegis-bv`, `aegis-menu`).
- **Langue** : interface EN/FR (`--lang`, option `L` du menu, prompt au
  premier lancement, choix conservé dans `~/.aegis_lang`). Les statuts
  machine (`PROVED`, `CACHED`, `CANDIDATE`, `FAILED`, `BUDGET_EXHAUSTED`,
  …), les clés JSON et le code Lean généré ne sont JAMAIS traduits.

## Installation
```bash
pip install -e .            # package aegis_bv + points d'entrée
aegis-bv --expr "(x * 73)" --consts 0,1,3,73 --max-cost 4
aegis-menu
```

Langue : `aegis-bv --lang fr` (ou `--lang en`) ; le menu interactif demande
une seule fois (`1` English / `2` Français), mémorise le choix dans
`~/.aegis_lang` et ne télécharge à la demande que le fichier
`locales/<lang>/strings.json` de la langue choisie.

## Test rapide — UNE commande (Colab)
```python
!curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py
```

## Oracles
1. Test différentiel (base + aléatoire + CEX).
2. Équivalence symbolique Bitwuzla QF_BV — UNSAT = preuve.
3. Lean 4 `bv_decide` — théorème + audit `#print axioms`.

Codes retour CLI : 0 artefact écrit + revérifié ; 2 échec (ne prouve PAS
l'optimalité) ; 3 incohérence de coût ; 4 re-vérification Lean échouée.

Voir [`aegis_bv/README.md`](aegis_bv/README.md) pour l'architecture complète.
