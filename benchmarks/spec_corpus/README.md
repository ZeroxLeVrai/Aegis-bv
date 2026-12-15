# Corpus SPEC — subset acyclique

Ce répertoire contient les sources C passées au workflow
**Aegis-bv SPEC bench** (`.github/workflows/spec-bench.yml`,
déclenché manuellement via *Run workflow*).

Chaque `.c` du répertoire est compilé sur le runner :

```bash
clang -S -emit-llvm -O0 -Xclang -disable-O0-optnone
opt -passes=mem2reg
```

puis passé à `benchmarks/spec_extract.py` (classification fail-closed par
fonction, `--prove` pour le pipeline complet oracles + Lean 4.28.0).

Le rapport (`spec_acyclic.md` + JSON + log) et les `.ll` générés sont
publiés en artefacts du run, et le tableau Markdown est reproduit dans le
résumé du run.

Périmètre fail-closed (rappels) : boucles rejetées, `load`/`store`/`alloca`
rejetés, `call` rejeté — les rejets sont listés avec leur raison, jamais
masqués. Pour les vraies sources SPEC CPU 2017, déposer ici les fichiers
`.c` retenus (ou pointer un autre répertoire via l'input `corpus_dir`).
