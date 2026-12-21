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
   `noalias`, sans store/appel/atomique dans la fonction et avec des GEP à
   indices constants ou symboliques typés sont abstraits. Deux loads d'une
   même adresse ne sont aliases que dans le même bloc et avec le même type.
   Le load reste dans le LLVM original ; seul le bloc pur en aval reçoit une
   entrée fraîche typée.
4. **Refus explicite.** Toute forme non modélisée (aliasing inconnu, indice
   absent ou mal typé, flottant, shuffle complexe, division non prise en
   charge) conserve le comportement fail-closed existant.
5. **Différentiels avant intégration.** Les transformations sont comparées
   à l'évaluateur IR de référence sur des cas limites et des tirages
   déterministes. Aucun gain de coût ne dispense de la preuve Lean.

## État des quatre chantiers

| Chantier | État 0.6.4 | Livrable / limite |
|---|---|---|
| Modèle mémoire formel général pour buffers et boucles | **PLANNED** | Le modèle Lean actuel reste limité au forwarding et au non-aliasing partiel. |
| Levée noalias en lecture seule | **IMPLEMENTED** | `upstream.noalias_readonly_load_plan` + scanner ; indices symboliques identiques aliases par bloc, loads conservés dans le source. |
| SIMD massif, lane-crossing shuffles, gather/scatter et IEEE-754 | **PLANNED** | Aucun nouvel opérateur ou nouvel oracle SIMD/float n'est prétendument implémenté. |
| Coût micro-architectural dans l'extracteur e-graph Rust | **IMPLEMENTED (heuristique)** | `egraph_extract.rs --uarch-extract` utilise les latences approximatives de `uarch_twin`; Lean 4 reste le seul juge final. |
| Réduction polynomiale locale modulo `2^w` | **IMPLEMENTED** | `upstream.reduce_polynomial_program` + étage candidat `poly`, avec Horner, factorisation par coefficient et bornage. |
| Bornes `omega` pour 1 à 6 entrées | **IMPLEMENTED** | `lean_judge._bound_haves` centralise `hlt`…`hlt6` sans changer le juge. |
| Bases de Gröbner et déblocage complet des mixeurs bit-à-bit (`fmix64`) | **PLANNED** | Les XOR/shifts ne sont pas assimilés à une addition modulaire ; aucune normalisation approximative. |

## Passe amont 1 — mémoire noalias en lecture seule

La passe analyse le module AST sans réécrire le texte source. Pour chaque
load admissible, elle retourne le type entier du résultat et une clé
d'adresse canonicalisée (base, type GEP et indices typés). Le scanner utilise
ce type pour reconnaître le résultat du load comme une variable libre fraîche
du segment pur suivant. Des indices symboliques identiques peuvent partager
cette entrée, uniquement dans le même bloc et pour le même type de load.

Conséquences :

- le load reste présent dans le fichier et dans toute réécriture du segment ;
- la preuve Lean porte sur le calcul pur pour une valeur chargée arbitraire ;
- aucun claim d'équivalence de la fonction mémoire complète n'est fait ;
- un pointeur sans `noalias`, une écriture, un appel, un load volatile/atomique
  ou un GEP à indice absent/mal typé reste refusé.

## Passe amont 2 — polynômes modulaires

`reduce_polynomial_program` analyse les runs contigus d'opérations
`add`/`sub`/`mul`. Chaque run est converti en polynôme à coefficients modulaires,
puis réémis avec une forme de Horner bornée ou une factorisation des monômes
de même coefficient. Le candidat de coût minimal est choisi, puis revérifié
différentiellement. Les runs dont l'expression est trop grande ou dont le coût
n'est pas strictement inférieur sont laissés intacts. Le pipeline repasse ensuite
ce candidat dans `optimize_ir` (`poly → constmul`) et n'ajoute le résultat que s'il
réduit encore strictement le coût ; la spec originale reste la cible des oracles.

Le pipeline ajoute le résultat comme candidat `poly`. Les oracles et le juge
Lean reçoivent la spécification originale ; le candidat ne devient jamais un
statut de preuve direct.

## Routage `omega` en lot

`build_suite` et `certify_batch` reconnaissent les expressions linéaires avec
multiplications par constantes, y compris lorsque le candidat factorisé contient
encore un `mul`. L'analyse syntaxique refuse les produits de deux expressions
non constantes, les divisions, les shifts et les opérations bit-à-bit non
supportées par cette analyse linéaire. Les signatures de 1 à 6 entrées émettent toutes les bornes
`hlt`…`hlt6`; un échec du mode ring conserve l'escalade fail-closed vers les
autres juges.

## Extraction micro-architecturale optionnelle

`egraph_extract.rs --uarch-extract` accepte un second poids par e-nœud,
fourni par `uarch_twin.op_uarch_latency`. Ce poids est une latence approximative
du modèle, pas une mesure cycle-exacte ni un oracle. Le protocole historique
reste utilisé sans l'argument. Si le modèle est incomplet ou si le kernel
échoue, l'extraction retombe sur le coût abstrait ; aucun statut de preuve n'est
modifié.

## Non-objectifs de cette alpha

- modèle mémoire complet pour les buffers modifiables et les boucles ;
- gather/scatter, permutations lane-crossing et IEEE-754 ;
- mesure micro-architecturale cycle-exacte dans le branch-and-bound Rust
  (le mode `--uarch-extract` reste une heuristique approximative) ;
- bases de Gröbner ou réduction complète des mixeurs contenant XOR/shifts.

Ces éléments restent **PLANNED** jusqu'à leurs sémantiques, leurs preuves et
leurs tests différentiels propres.
