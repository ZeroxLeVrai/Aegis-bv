# v13/egraph.py — alias de compatibilité vers aegis_bv.egraph (mocking intact).
import sys
import aegis_bv.egraph as _m
sys.modules[__name__] = _m
