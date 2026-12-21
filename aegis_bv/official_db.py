"""Résolution du pack Lean officiel, sans fabrication de preuves."""

from __future__ import annotations

import os


class OfficialPackUnavailable(ValueError):
    pass


def official_pack_path():
    configured = os.environ.get("AEGIS_OFFICIAL_DB_PATH")
    if configured:
        if not os.path.isfile(configured):
            raise OfficialPackUnavailable("AEGIS_OFFICIAL_DB_PATH introuvable")
        return configured
    bundled = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "official_lean_db.json")
    if os.path.isfile(bundled):
        return bundled
    raise OfficialPackUnavailable(
        "pack officiel absent ; définir AEGIS_OFFICIAL_DB_PATH")


def sync_official_db(verbose=False):
    try:
        from .lean_library import sync_lean_db
    except ImportError:
        from lean_library import sync_lean_db
    path = official_pack_path()
    return sync_lean_db(path, verbose=verbose, require_proved=True)
