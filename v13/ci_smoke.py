# v13/ci_smoke.py — alias de compatibilité vers aegis_bv.ci_smoke (mocking intact).
import sys
import aegis_bv.ci_smoke as _m
sys.modules[__name__] = _m
