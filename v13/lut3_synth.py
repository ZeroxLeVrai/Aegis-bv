# v13/lut3_synth.py — alias de compatibilité vers aegis_bv.lut3_synth (mocking intact).
import sys
import aegis_bv.lut3_synth as _m
sys.modules[__name__] = _m
