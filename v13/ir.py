# v13/ir.py — alias de compatibilité vers aegis_bv.ir (mocking intact).
import sys
import aegis_bv.ir as _m
sys.modules[__name__] = _m
