"""Paquet de compatibilité : `import v13.<nom>` → module réel `aegis_bv/<nom>`.

V24 « Beyond Minotaur & Souper » : les 22 shims statiques v13/*.py sont
supprimés. Un MetaPathFinder léger (~20 lignes) redirige dynamiquement toute
requête `v13.<nom>` vers le module réel résolu depuis le dossier `aegis_bv/`
(convention d'import à plat du dépôt) et partage EXACTEMENT le même objet
module dans sys.modules (pas de copie, pas de double état). Fail-closed :
`import v13.inexistant` lève ImportError.
"""

import importlib
import importlib.abc
import importlib.machinery
import os
import sys

_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "aegis_bv"))


class _V13AliasLoader(importlib.abc.Loader):
    def __init__(self, real):
        self._real = real

    def create_module(self, spec):
        return self._real  # même objet module que aegis_bv/<nom>

    def exec_module(self, module):  # déjà exécuté lors de l'import réel
        return None


class _V13RedirectFinder(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path=None, target=None):
        if not fullname.startswith("v13."):
            return None
        name = fullname.split(".", 1)[1]
        if not name or "." in name:
            return None
        if _DIR not in sys.path:
            sys.path.insert(0, _DIR)
        real = importlib.import_module(name)  # fail-closed : ImportError si absent
        return importlib.machinery.ModuleSpec(
            fullname, _V13AliasLoader(real), origin=real.__file__)


sys.meta_path.insert(0, _V13RedirectFinder())
