# v13/ops_ext.py — alias de compatibilité vers aegis_bv.ops_ext (mocking intact).
import sys
import aegis_bv.ops_ext as _m
sys.modules[__name__] = _m
