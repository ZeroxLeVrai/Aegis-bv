# 0.6.4

Pivot architectural unifié, en alpha : deux passes amont isolées, sans
modification de la chaîne de preuve Lean 4.

## Invariants non négociables

1. **TCB inchangé.** Les passes sont des générateurs de candidats et de
   blocs d'analyse. Elles ne retournent jamais `OK`/`PROVED` et ne modifient
   ni `bv_decide`, ni `toNat + omega`, ni l'audit `#print axioms`.
2. **Spécification originale conservée.** Un candidat polynomial est comparé
   à la spécification IR d'origine par les oracles habituels. La normalisation
   ne remplace jamais le juge par une heuristique.
3. **Mémoire fail-closed.** Seuls les loads non volatils d'un pointeur
   `noalias`, sans store/appel/atmique dans la fonction et avec des GEP à
   indices constants sont abstraits. Le load reste dans le LLVM original ;
   seul le bloc pur en aval reçoit une entrée fraîche typée.
4. **Refus explicite.** Toute forme non modélisée (aliasing inconnu, indice
   dynamique, flottant, shuffle complexe, division non prise en charge)
   conserve le comportement fail-closed existant.
5. **Différentiels avant intégration.** Les transformations sont comparées
   à l'évaluateur IR de référence sur des cas limites et des tirages
   déterministes. Aucun gain de coût ne dispense de la preuve Lean.

## État des quatre chantiers

| Chantier | État 0.6.4 | Livrable / limite |
|---|---|---|
| Modèle mémoire formel général pour buffers et boucles | **PLANNED** | Le modèle Lean actuel reste limité au forwarding et au non-aliasing partiel. |
| Levée noalias en lecture seule | **IMPLEMENTED** | `upstream.noalias_readonly_load_types` + intégration au scanner ; loads conservés dans le source. |
| SIMD massif, lane-crossing shuffles, gather/scatter et IEEE-754 | **PLANNED** | Aucun nouvel opérateur ou nouvel oracle SIMD/float n'est prétendument implémenté. |
| Coût micro-architectural dans l'extracteur e-graph Rust | **PLANNED** | `uarch_twin`/`llvm-mca` restent au classement final ; aucune modification de l'extracteur. |
| Réduction polynomiale locale modulo `2^w` | **IMPLEMENTED** | `upstream.reduce_polynomial_program` + étage candidat `poly`, avec Horner et bornage des expressions. |
| Bases de Gröbner et déblocage complet des mixeurs bit-à-bit (`fmix64`) | **PLANNED** | Les XOR/shifts ne sont pas assimilés à une addition modulaire ; aucune normalisation approximative. |

## Passe amont 1 — mémoire noalias en lecture seule

La passe analyse le module AST sans réécrire le texte source. Pour chaque
load admissible, elle retourne le type entier du résultat. Le scanner
utilise ce type pour reconnaître le résultat du load comme une variable
libre fraîche du segment pur suivant.

Conséquences :

- le load reste présent dans le fichier et dans toute réécriture du segment ;
- la preuve Lean porte sur le calcul pur pour une valeur chargée arbitraire ;
- aucun claim d'équivalence de la fonction mémoire complète n'est fait ;
- un pointeur sans `noalias`, une écriture, un appel, un load volatile/atomique
  ou un GEP non constant reste refusé.

## Passe amont 2 — polynômes modulaires

`reduce_polynomial_program` analyse les runs contigus d'opérations
`add`/`sub`/`mul`. Chaque run est converti en polynôme à coefficients modulaires,
puis réémis avec une forme de Horner bornée. Les runs dont l'expression
expandée est trop grande ou dont le coût n'est pas strictement inférieur sont
laissés intacts.

Le pipeline ajoute le résultat comme candidat `poly`. Les oracles et le juge
Lean reçoivent la spécification originale ; le candidat ne devient jamais un
statut de preuve direct.

## Non-objectifs de cette alpha

- modèle mémoire complet pour les buffers modifiables et les boucles ;
- gather/scatter, permutations lane-crossing et IEEE-754 ;
- objectif micro-architectural dans le branch-and-bound Rust ;
- bases de Gröbner ou réduction complète des mixeurs contenant XOR/shifts.

Ces éléments restent **PLANNED** jusqu'à leurs sémantiques, leurs preuves et
leurs tests différentiels propres.
