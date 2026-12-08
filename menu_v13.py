"""Alias de compatibilité V17 → menu (Aegis-bv V18)."""
import sys
import menu as _m
sys.modules[__name__] = _m
