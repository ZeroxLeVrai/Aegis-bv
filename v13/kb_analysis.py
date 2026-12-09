# v13/kb_analysis.py — alias de compatibilité vers aegis_bv.kb_analysis (mocking intact).
import sys
import aegis_bv.kb_analysis as _m
sys.modules[__name__] = _m
