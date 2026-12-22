# Contribuer à Aegis-bv

Merci de votre intérêt ! Le projet est en **pré-alpha (`0.6.7`)** : l'API et
la CLI peuvent changer à tout moment.

## La règle d'or : fail-closed

Toute contribution doit respecter l'invariant central du projet :

- **Aucun statut `OK`/`PROVED` sans preuve Lean 4 effective** (`bv_decide` ou
  transfert `toNat` + `omega`), suivie d'un audit `#print axioms` sur liste
  blanche stricte : `{propext, Classical.choice, Quot.sound,
  Lean.ofReduceBool, Lean.trustCompiler}`. Zéro `sorry`, zéro Mathlib.
- **Un diagnostic ne change jamais un statut** : `FAILED` reste `FAILED`, le
  diagnostic n'est que de l'observation actionnable.
- **Aucun oracle n'est affaibli** pour gagner en performance : les
  optimisations doivent être des re-miroirs exacts (comparaison
  différentielle obligatoire pour tout chemin d'évaluation).

## Environnement

```bash
git clone https://github.com/ZeroxLeVrai/Aegis-bv && cd Aegis-bv
pip install -e .
python3 -m unittest discover -s tests
```

- **Lean 4.28.0** et **Bitwuzla 0.11.1** sont requis pour les tests
  d'intégration de preuve ; sans eux, ces tests sont skippés proprement
  (`skipUnless`) — les statuts restent fail-closed.
- Rust (stable) est optionnel : le moteur est compilé à la volée.

## Style

- Python stdlib pur (aucune dépendance runtime) ; docstrings en français ;
  statuts, codes de diagnostic et clés JSON en anglais, non traduits.
- Un commit par intention, message explicite ; ne jamais committer de
  fichiers générés (`__pycache__/`, `*.pyc`, artefacts `.lean`).
- Les locales `aegis_bv/locales/{en,fr}/strings.json` doivent rester alignées
  (les clés sont comparées par un test).

## Soumettre

1. Ouvrez une issue (template « bug » ou « amélioration ») si le sujet n'est
   pas déjà couvert.
2. Branche courte, PR avec le template (section « Fail-closed checklist »).
3. La CI doit être verte (Lean 4.28.0 + Bitwuzla réels).
