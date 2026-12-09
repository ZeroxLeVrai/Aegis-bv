# v13/rulepack.py — alias de compatibilité vers aegis_bv.rulepack (mocking intact).
import sys
import aegis_bv.rulepack as _m
sys.modules[__name__] = _m
