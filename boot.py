#!/usr/bin/env python3
"""Amorce Aegis-bv pour Google Colab — UNE seule commande :

    !curl -fsSL -o /tmp/boot.py https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/boot.py && python /tmp/boot.py

Sélection de langue AU TOUT DÉBUT (English/Français) : AEGIS_LANG →
~/.aegis_lang → prompt interactif (EN) → `fr` en non-interactif. Quand
boot.py est téléchargé seul, un mini-i18n embarqué assure le prompt et le
téléchargement du SEUL fichier `locales/<lang>/strings.json`.

Variables : AEGIS_REPO / AEGIS_REPO_DIR / AEGIS_BRANCH (repli V13_* compat).
"""

import io
import json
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


# ── i18n : module complet du dépôt si disponible, sinon mini-i18n embarqué ──
_MINI_FALLBACK = {
    "fr": {
        "boot.banner": " Aegis-bv — Superoptimiseur certifié Lean 4 · amorce Colab",
        "boot.repo_ready": "  ✓ dépôt prêt dans {path} ({how})",
        "boot.repo_error": "  ✗ récupération du dépôt : {etype} : {e}",
        "boot.interrupted": "\n⏹ interrompu — les livrables Optimized_*.lean restent valides.",
    },
    "en": {
        "boot.banner": " Aegis-bv — Lean 4-certified BitVec superoptimizer · Colab bootstrap",
        "boot.repo_ready": "  ✓ repository ready in {path} ({how})",
        "boot.repo_error": "  ✗ repository fetch: {etype} : {e}",
        "boot.interrupted": "\n⏹ interrupted — the Optimized_*.lean deliverables remain valid.",
    },
}
_mini_lang = ["fr"]
_mini_strings = {}


def _mini_select():
    env = os.environ.get("AEGIS_LANG", "").strip().lower()
    if env in ("en", "fr"):
        _mini_lang[0] = env
        return env
    lang_file = os.path.join(os.path.expanduser("~"), ".aegis_lang")
    if os.path.isfile(lang_file):
        try:
            with open(lang_file, encoding="utf-8") as f:
                saved = f.read().strip().lower()
            if saved in ("en", "fr"):
                _mini_lang[0] = saved
                return saved
        except OSError:
            pass
    try:
        tty = bool(sys.stdin.isatty())
    except Exception:
        tty = False
    if tty:
        _W = 62

        def _row(s):
            return "║" + (" " + s).ljust(_W) + "║"

        print("╔" + "═" * _W + "╗")
        print(_row("Aegis-bv — Language Selection / Choix de la langue"))
        print("╠" + "═" * _W + "╣")
        print(_row("[1]  English  (default)"))
        print(_row("[2]  Français"))
        print("╚" + "═" * _W + "╝")
        try:
            choice = input("  Choice / Choix [1/2] : ").strip().lower()
        except (EOFError, OSError):
            choice = ""
        lang = "fr" if choice == "2" else "en"
        try:
            with open(lang_file, "w", encoding="utf-8") as f:
                f.write(lang)
        except OSError:
            pass
    else:
        lang = "fr"
    _mini_lang[0] = lang
    return lang


def _mini_load(lang):
    """Télécharge UNIQUEMENT `aegis_bv/locales/<lang>/strings.json` (cache)."""
    root = os.path.dirname(os.path.abspath(__file__))
    for base in (os.path.join(root, "aegis_bv"),
                 root):
        local = os.path.join(base, "locales", lang, "strings.json")
        if os.path.isfile(local):
            return local
    cache = os.path.join(os.path.expanduser("~"), ".cache", "aegis-bv",
                         "locales", lang, "strings.json")
    if os.path.isfile(cache):
        return cache
    url = ("https://raw.githubusercontent.com/ZeroxLeVrai/Aegis-bv/main/"
           f"aegis_bv/locales/{lang}/strings.json")
    try:
        with urllib.request.urlopen(url, timeout=30) as resp:
            data = resp.read()
        os.makedirs(os.path.dirname(cache), exist_ok=True)
        tmp = cache + ".part"
        with open(tmp, "wb") as f:
            f.write(data)
        os.replace(tmp, cache)
    except Exception:
        return None
    return cache


def _mini_tr(key, **kwargs):
    lang = _mini_lang[0]
    if lang not in _mini_strings:
        strings = {}
        path = _mini_load(lang)
        if path:
            try:
                with open(path, encoding="utf-8") as f:
                    loaded = json.load(f)
                if isinstance(loaded, dict):
                    strings = loaded
            except (OSError, ValueError):
                pass
        _mini_strings[lang] = strings
    s = _mini_strings[lang].get(key)
    if s is None:
        s = _MINI_FALLBACK.get(lang, {}).get(key, key)
    if kwargs:
        try:
            s = s.format(**kwargs)
        except Exception:
            pass
    return s


try:
    _HERE = os.path.dirname(os.path.abspath(__file__))
    for _p in (_HERE, os.path.join(_HERE, "aegis_bv")):
        if _p not in sys.path:
            sys.path.insert(0, _p)
    from aegis_bv.i18n import select_language_interactive, tr  # noqa: E402
except Exception:  # boot.py téléchargé seul → mini-i18n embarqué
    select_language_interactive = _mini_select
    tr = _mini_tr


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
            raise RuntimeError(tr("boot.archive_path_refused", name=member.name))
        target = os.path.realpath(os.path.join(dest, member.name))
        if target != root and not target.startswith(root + os.sep):
            raise RuntimeError(tr("boot.archive_outside_dest", name=member.name))
        if member.issym() or member.islnk() or member.isdev():
            raise RuntimeError(tr("boot.archive_member_refused", name=member.name))
    tf.extractall(dest)


def _install_staged(path, staged_repo):
    """Installe par rename et conserve l'ancien chemin en .previous."""
    parent = os.path.dirname(os.path.abspath(path)) or "."
    os.makedirs(parent, exist_ok=True)
    if os.path.islink(path):
        raise RuntimeError(tr("boot.symlink_refused", path=path))
    backup = None
    if os.path.lexists(path):
        backup = path + ".previous"
        if os.path.lexists(backup):
            raise RuntimeError(tr("boot.backup_exists", backup=backup))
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
                if backup:
                    return tr("boot.how_clone_backup", backup=backup)
                return tr("boot.how_clone")

        archive_dir = os.path.join(stage_root, "archive")
        os.makedirs(archive_dir)
        url = f"https://codeload.github.com/{REPO}/tar.gz/refs/heads/{BRANCH}"
        with urllib.request.urlopen(url, timeout=180) as resp:
            with tarfile.open(fileobj=io.BytesIO(resp.read()), mode="r:gz") as tf:
                _safe_extract(tf, archive_dir)

        entries = os.listdir(archive_dir)
        if len(entries) != 1:
            raise RuntimeError(tr("boot.archive_root_not_unique"))
        inner = os.path.join(archive_dir, entries[0])
        if not os.path.isdir(inner) or not have_repo(inner):
            raise RuntimeError(tr("boot.archive_no_entry"))
        backup = _install_staged(path, inner)
        if backup:
            return tr("boot.how_archive_backup", backup=backup)
        return tr("boot.how_archive")
    finally:
        shutil.rmtree(stage_root, ignore_errors=True)


def ensure_repo(path=DIR):
    if os.path.islink(path):
        raise RuntimeError(tr("boot.repo_is_symlink", path=path))
    if have_repo(path):
        if not is_git_checkout(path):
            # Installation par archive (pas de .git) : un `git pull` est
            # voué à l'échec et laisserait une version obsolète. On
            # re-télécharge ; l'ancien contenu est sauvegardé en `.previous`.
            print(tr("boot.no_git_install"))
            return path, _fetch_staged(path)
        r = _git("-C", path, "pull", "--ff-only", "-q")
        if r.returncode == 0:
            return path, tr("boot.how_pull")
        print(tr("boot.pull_failed"))
        return path, tr("boot.how_pull_failed")
    return path, _fetch_staged(path)


def main():
    # Langue AU TOUT DÉBUT (avant tout clonage / installation).
    select_language_interactive()
    print("═" * 66)
    print(tr("boot.banner"))
    print("═" * 66)
    try:
        path, how = ensure_repo()
    except Exception as e:
        print(tr("boot.repo_error", etype=type(e).__name__, e=e)); return 1
    print(tr("boot.repo_ready", path=path, how=how))
    import runpy
    target = os.path.join(path, "menu.py")
    sys.argv = [target]
    try:
        runpy.run_path(target, run_name="__main__")
    except SystemExit as e:
        return e.code or 0
    except KeyboardInterrupt:
        print(tr("boot.interrupted"))
        return 130
    return 0


if __name__ == "__main__":
    sys.exit(main())
