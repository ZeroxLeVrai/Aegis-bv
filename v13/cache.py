# v13/cache.py — alias de compatibilité vers aegis_bv.cache (mocking intact).
import sys
import aegis_bv.cache as _m
sys.modules[__name__] = _m
