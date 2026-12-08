# v13/pipeline.py — alias de compatibilité vers aegis_bv.pipeline (mocking intact).
import sys
import aegis_bv.pipeline as _m
sys.modules[__name__] = _m
