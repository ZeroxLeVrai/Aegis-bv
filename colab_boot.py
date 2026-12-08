"""Alias de compatibilité V17 → boot (Aegis-bv V18)."""
import sys
import boot as _m
sys.modules[__name__] = _m
