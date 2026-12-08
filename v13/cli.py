# v13/cli.py — alias de compatibilité vers aegis_bv.cli (mocking intact).
import sys
import aegis_bv.cli as _m
sys.modules[__name__] = _m
