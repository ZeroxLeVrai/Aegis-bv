# v13/smt_synth.py — alias de compatibilité vers aegis_bv.smt_synth (mocking intact).
import sys
import aegis_bv.smt_synth as _m
sys.modules[__name__] = _m
