## Summary

<!-- Qu'est-ce que cette PR change, et pourquoi ? Un point par changement. -->

## Verification

<!-- Commandes lancées et résultats : -->
<!-- - python3 -m unittest discover -s tests -->
<!-- - python3 -m py_compile aegis_bv/*.py tests/*.py -->
<!-- - CI : verte sur Lean 4.28.0 + Bitwuzla ? -->

## Fail-closed checklist

<!-- Cochez si pertinent ; la preuve n'est jamais affaiblie par une PR. -->

- [ ] Aucun statut `OK`/`PROVED` sans preuve Lean effective + `#print axioms` propre
- [ ] Les statuts/diagnostics restent honnêtes (un diagnostic ne change jamais un statut)
- [ ] Tests existants verts (hors `test_v19_1`, Bitwuzla absent du sandbox)
