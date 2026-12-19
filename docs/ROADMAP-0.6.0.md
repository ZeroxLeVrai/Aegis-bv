# Roadmap 0.6.0 — chantier Python→Rust, mesuré avant tout

Historique : [ROADMAP-0.5.6.md](ROADMAP-0.5.6.md) (0.5.x — vitrine,
fidélité iN, corpus clang réel). La 0.6.0 change de chantier : **la
rapidité du chemin LLVM IR**, sans toucher à l'invariant fail-closed.

## Constat mesuré (0.6.0, fixture LLVM IR 369 Ko, sandbox)

| Étape | Temps | Part du `parse_module` |
|---|---|---|
| Tokenizer Python (`re`, tourne en C) | 105 ms | 38 % |
| Parser récursif pur-Python | 173 ms | **62 %** |

Leçon apprise en 0.6.0 : porté tel quel en subprocess + sérialisation TSV,
le kernel lexer est **plus lent** que le tokenizer `re` (5 ms kernel vs
30 ms de parse TSV) — mesuré, assumé, repositionné. **Le goulot est le
parser**, et il ne sera gagné que par un parser Rust consommant le lexer
Rust in-process, sans sérialisation.

## Règles d'or du chantier (non négociables)

1. **Fail-closed inchangé** : le côté Rust ne décide jamais d'un statut ;
   le juge reste Lean 4 + `#print axioms`. Un kernel n'est dans le TCB que
   s'il participe à un livrable de preuve.
2. **Chaque portage derrière un flag** (`AEGIS_RUST_LEX`, puis
   `AEGIS_RUST_PARSE`…), défaut OFF, canary d'équivalence par processus,
   fallback fail-soft vers le chemin Python (référence).
3. **Pur `std`**, compilé à la volée par `rustc` (patron des 3 kernels
   existants) — zéro dépendance runtime, `dependencies = []` intact.
4. **Bench en CI avant/après** (`bench-rust` + fixture corpus) : un
   portage qui ne gagne pas ne rentre pas.

## P1 — Parser LLVM IR en Rust (le goulot mesuré)

- `ll_parser.rs` : consomme les tokens de `ll_lexer.rs` **in-process** et
  émet la même structure que `ll_ast.parse_module` (sérialisation une fois
  en sortie, plus de walk token-par-token en Python).
- Contrat d'équivalence : même AST que le parser Python sur le corpus de
  tests + corpus clang réel (comparaison sérialisée) ; refus identiques
  (fail-soft → parser Python, qui lève l'erreur canonique).
- Gain attendu : ~2× sur le chemin `--ll` / `--compile-c` / corpus
  (suppression des 62 %).

## P2 — Extraction e-graph en Rust

- Le branch-and-bound d'`egraph.py` (extraction de candidats) est la
  boucle chaude restante côté synthèse ; le moteur Rust fait déjà la
  synthèse — y intégrer l'extraction évite un aller-retour de structures.
- Même contrat : le Rust propose, Python/Lean disposent.

## P3 — Frontend d'expressions (`frontend.py`)

- Parsing/évaluation des expressions en mode batch/corpus. Priorité
  moindre : mesurer d'abord après P1/P2.

## Allégement du dépôt (fait en 0.6.0)

- 0 module orphelin sur 42 (audit d'accessibilité depuis les points
  d'entrée) ; 6 findings vulture (imports/variables inutilisés) nettoyés.
- `aegis_bv/.cache`, `aegis_bv/.build`, artefacts de tests `*.lean` :
  non suivis, documentés dans `.gitignore`.

## Hors périmètre 0.6.0 (rappels)

- Mur SMT mul 64 bits dense (encodage SMT dédié) — P1 de la 0.5.x, toujours
  ouvert, indépendant du chantier Rust.
- Aegis-bench v0 (kernels permissifs + criterion), golden verdicts élargis.
