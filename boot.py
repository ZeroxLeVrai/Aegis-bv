#!/usr/bin/env python3
"""Amorce Aegis-bv pour Google Colab — UNE seule commande :

    !curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py

Variables : AEGIS_REPO / AEGIS_REPO_DIR / AEGIS_BRANCH (repli V13_* compat).
"""

import io
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

REPO = os.environ.get("AEGIS_REPO", os.environ.get("V13_REPO", "ZeroxLeVrai/Aegis-bv"))
DIR = os.path.expanduser(os.environ.get("AEGIS_REPO_DIR", os.environ.get("V13_REPO_DIR", "~/Aegis-bv")))
BRANCH = os.environ.get("AEGIS_BRANCH", os.environ.get("V13_BRANCH", "main"))


def have_repo(path=DIR):
    return (os.path.isfile(os.path.join(path, "menu.py"))
            or os.path.isfile(os.path.join(path, "menu_v13.py")))


def is_git_checkout(path=DIR):
    """Vrai checkout Git (.git est un dossier ; un fichier pour worktree/submodule)."""
    dotgit = os.path.join(path, ".git")
    return os.path.isdir(dotgit) or os.path.isfile(dotgit)


def _git(*args):
    return subprocess.run(["git", *args], capture_output=True, text=True, timeout=300)


def _safe_extract(tf, dest):
    root = os.path.realpath(dest)
    for member in tf.getmembers():
        name = member.name.replace("\\", "/")
        if name.startswith("/") or ".." in name.split("/"):
            raise RuntimeError(f"chemin refusé dans l'archive : {member.name!r}")
        target = os.path.realpath(os.path.join(dest, member.name))
        if target != root and not target.startswith(root + os.sep):
            raise RuntimeError(f"archive tar hors destination : {member.name!r}")
        if member.issym() or member.islnk() or member.isdev():
            raise RuntimeError(f"type de membre refusé : {member.name!r}")
    tf.extractall(dest)


def _install_staged(path, staged_repo):
    """Installe par rename et conserve l'ancien chemin en .previous."""
    parent = os.path.dirname(os.path.abspath(path)) or "."
    os.makedirs(parent, exist_ok=True)
    if os.path.islink(path):
        raise RuntimeError(f"refus d'écraser un lien symbolique : {path}")
    backup = None
    if os.path.lexists(path):
        backup = path + ".previous"
        if os.path.lexists(backup):
            raise RuntimeError(
                f"sauvegarde déjà présente : {backup}; aucune donnée écrasée")
        os.replace(path, backup)
    try:
        os.replace(staged_repo, path)
    except BaseException:
        if backup and os.path.lexists(backup) and not os.path.lexists(path):
            os.replace(backup, path)
        raise
    return backup


def _fetch_staged(path):
    """Télécharge le dépôt en staging (clone ou archive) puis installe par
    rename ; l'ancien contenu, s'il existe, est conservé en `.previous`."""
    parent = os.path.dirname(os.path.abspath(path)) or "."
    os.makedirs(parent, exist_ok=True)
    stage_root = tempfile.mkdtemp(prefix=".aegis-bv-stage-", dir=parent)
    try:
        if shutil.which("git") is not None:
            clone_dir = os.path.join(stage_root, "clone")
            r = _git("clone", "-q", "--depth", "1", "--branch", BRANCH,
                     f"https://github.com/{REPO}.git", clone_dir)
            if r.returncode == 0 and have_repo(clone_dir) and is_git_checkout(clone_dir):
                backup = _install_staged(path, clone_dir)
                how = "git clone"
                if backup:
                    how += f" (ancien dépôt conservé : {backup})"
                return how

        archive_dir = os.path.join(stage_root, "archive")
        os.makedirs(archive_dir)
        url = f"https://codeload.github.com/{REPO}/tar.gz/refs/heads/{BRANCH}"
        with urllib.request.urlopen(url, timeout=180) as resp:
            with tarfile.open(fileobj=io.BytesIO(resp.read()), mode="r:gz") as tf:
                _safe_extract(tf, archive_dir)

        entries = os.listdir(archive_dir)
        if len(entries) != 1:
            raise RuntimeError("archive inattendue : racine non unique")
        inner = os.path.join(archive_dir, entries[0])
        if not os.path.isdir(inner) or not have_repo(inner):
            raise RuntimeError("archive invalide : point d'entrée absent")
        backup = _install_staged(path, inner)
        how = "archive tar.gz"
        if backup:
            how += f" (ancien dépôt conservé : {backup})"
        return how
    finally:
        shutil.rmtree(stage_root, ignore_errors=True)


def ensure_repo(path=DIR):
    if os.path.islink(path):
        raise RuntimeError(f"chemin du dépôt est un lien symbolique : {path}")
    if have_repo(path):
        if not is_git_checkout(path):
            # Installation par archive (pas de .git) : un `git pull` est
            # voué à l'échec et laisserait une version obsolète. On
            # re-télécharge ; l'ancien contenu est sauvegardé en `.previous`.
            print("  ▸ installation sans .git — mise à jour par re-téléchargement.")
            return path, _fetch_staged(path)
        r = _git("-C", path, "pull", "--ff-only", "-q")
        if r.returncode == 0:
            return path, "git pull"
        print("  ⚠ git pull impossible — checkout existant conservé.")
        return path, "git pull failed; checkout preserved"
    return path, _fetch_staged(path)


def main():
    print("═" * 66)
    print(" Aegis-bv — Superoptimiseur certifié Lean 4 · amorce Colab")
    print("═" * 66)
    try:
        path, how = ensure_repo()
    except Exception as e:
        print(f"  ✗ récupération du dépôt : {type(e).__name__} : {e}"); return 1
    print(f"  ✓ dépôt prêt dans {path} ({how})")
    import runpy
    target = os.path.join(path, "menu.py")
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
