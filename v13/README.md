# v13 — compatibilité

Ce paquet n'est plus qu'une redirection : chaque accès `v13.<nom>` est
délegué dynamiquement vers `aegis_bv/<nom>` (voir `v13/__init__.py`).

Aucun code métier ne vit ici ; utilisez directement le paquet `aegis_bv`.

Les anciens points d'entrée (`menu_v13`, `colab_v13`, `colab_boot`) ont été
supprimés : utilisez `menu.py`, `colab_setup.py` et `boot.py` à la racine.
