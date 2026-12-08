# v13/const_mul.py — alias de compatibilité vers aegis_bv.const_mul.
import sys
import aegis_bv.const_mul as _m
sys.modules[__name__] = _m
