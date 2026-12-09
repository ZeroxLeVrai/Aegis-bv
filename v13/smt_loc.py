# v13/smt_loc.py — alias de compatibilité vers aegis_bv.smt_loc (mocking intact).
import sys
import aegis_bv.smt_loc as _m
sys.modules[__name__] = _m
