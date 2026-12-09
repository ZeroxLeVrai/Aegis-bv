# v13/i18n.py — alias de compatibilité vers aegis_bv.i18n.
import sys
import aegis_bv.i18n as _m
sys.modules[__name__] = _m
