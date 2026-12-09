# v13/optimal.py — alias de compatibilité vers aegis_bv.optimal (mocking intact).
import sys
import aegis_bv.optimal as _m
sys.modules[__name__] = _m
