# v13/frontend.py — alias de compatibilité vers aegis_bv.frontend (mocking intact).
import sys
import aegis_bv.frontend as _m
sys.modules[__name__] = _m
