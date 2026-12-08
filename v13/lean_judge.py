# v13/lean_judge.py — alias de compatibilité vers aegis_bv.lean_judge (mocking intact).
import sys
import aegis_bv.lean_judge as _m
sys.modules[__name__] = _m
