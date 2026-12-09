# v13/diagnose.py — alias de compatibilité vers aegis_bv.diagnose.
import sys
import aegis_bv.diagnose as _m
sys.modules[__name__] = _m
