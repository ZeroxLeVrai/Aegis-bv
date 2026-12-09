# v13/emit_simd.py — alias de compatibilité vers aegis_bv.emit_simd (mocking intact).
import sys
import aegis_bv.emit_simd as _m
sys.modules[__name__] = _m
