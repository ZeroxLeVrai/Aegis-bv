# v13/slicer.py — alias de compatibilité vers aegis_bv.slicer (mocking intact).
import sys
import aegis_bv.slicer as _m
sys.modules[__name__] = _m
