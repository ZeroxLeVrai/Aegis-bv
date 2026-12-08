#!/usr/bin/env python3
"""Amorce Aegis-bv V17 pour Google Colab — UNE seule commande :

    !curl -fsSL -o /tmp/v13boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/colab_boot.py && python /tmp/v13boot.py

Ce que fait l'amorce (stdlib uniquement, aucune dépendance) :
  1. Récupère le dépôt dans ~/Aegis-bv — `git clone --depth 1`
     (ou mise à jour `git pull` si déjà présent), avec repli automatique
     sur l'archive tar.gz si git est absent ;
  2. Lance l'interface interactive (menu_v13.py), qui installe elle-même
     rustc, Bitwuzla et Lean 4.28.0 au premier lancement.

Variables d'environnement (alias AEGIS_* prioritaires, V13_* conservés) :
    AEGIS_REPO_DIR / V13_REPO_DIR — répertoire d'installation (défaut : ~/Aegis-bv)
    AEGIS_REPO     / V13_REPO     — dépôt GitHub (défaut : ZeroxLeVrai/Aegis-bv)
    AEGIS_BRANCH   / V13_BRANCH   — branche à récupérer (défaut : main)
"""

import io
import os
import shutil
import subprocess
import sys
import tarfile
import urllib.request

REPO = os.environ.get("AEGIS_REPO",
                      os.environ.get("V13_REPO", "ZeroxLeVrai/Aegis-bv"))
DIR = os.path.expanduser(os.environ.get(
    "AEGIS_REPO_DIR", os.environ.get("V13_REPO_DIR", "~/Aegis-bv")))
BRANCH = os.environ.get("AEGIS_BRANCH", os.environ.get("V13_BRANCH", "main"))


def have_repo(path=DIR):
    return os.path.isfile(os.path.join(path, "menu_v13.py"))


def _git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True,
                          timeout=300)


def _safe_extract(tf, dest):
    """Extraction tar durcie : filtre 'data' (PEP 706) si disponible ;
    sinon validation manuelle des membres (pas de chemin absolu, pas de
    traversal, pas de liens) AVANT extraction."""
    try:
        tf.extractall(dest, filter="data")
        return
    except TypeError:
        pass
    root = os.path.realpath(dest)
    for m in tf.getmembers():
        target = os.path.realpath(os.path.join(dest, m.name))
        if target != root and not target.startswith(root + os.sep):
            raise RuntimeError(f"archive tar malveillante : {m.name!r}")
        if m.issym() or m.islnk():
            raise RuntimeError(f"lien refusé dans l'archive : {m.name!r}")
    tf.extractall(dest)


def ensure_repo(path=DIR):
    """Clone ou met à jour le dépôt. Repli : archive tar.gz sans git."""
    if have_repo(path):
        r = _git("-C", path, "pull", "--ff-only", "-q")
        if r.returncode == 0:
            return path, "git pull"
        print("  ⚠ mise à jour git impossible — nouvelle récupération…")
        shutil.rmtree(path, ignore_errors=True)
    if shutil.which("git") is not None:
        r = _git("clone", "-q", "--depth", "1",
                 f"https://github.com/{REPO}.git", path)
        if r.returncode == 0 and have_repo(path):
            return path, "git clone"
    url = f"https://codeload.github.com/{REPO}/tar.gz/refs/heads/{BRANCH}"
    tmp = path + ".tmp"
    shutil.rmtree(tmp, ignore_errors=True)
    os.makedirs(tmp)
    with urllib.request.urlopen(url, timeout=180) as resp:
        with tarfile.open(fileobj=io.BytesIO(resp.read()),
                          mode="r:gz") as tf:
            _safe_extract(tf, tmp)
    inner = os.path.join(tmp, os.listdir(tmp)[0])
    shutil.rmtree(path, ignore_errors=True)
    shutil.move(inner, path)
    shutil.rmtree(tmp, ignore_errors=True)
    if not have_repo(path):
        raise RuntimeError("récupération du dépôt impossible "
                           "(git et archive tar.gz ont échoué)")
    return path, "archive tar.gz"


def main():
    print("═" * 66)
    print(" Aegis-bv V17 — Superoptimiseur certifié Lean 4 · amorce Colab")
    print("═" * 66)
    try:
        path, how = ensure_repo()
    except Exception as e:
        print(f"  ✗ récupération du dépôt : {type(e).__name__} : {e}")
        return 1
    print(f"  ✓ dépôt prêt dans {path} ({how})")
    import runpy
    target = os.path.join(path, "menu_v13.py")
    sys.argv = [target]
    try:
        runpy.run_path(target, run_name="__main__")
    except SystemExit as e:
        return e.code or 0
    except KeyboardInterrupt:
        print("\n⏹ interrompu — les livrables Optimized_*.lean restent valides.")
        return 130
    return 0


if __name__ == "__main__":
    sys.exit(main())
