# v13/llvm_flags.py — alias de compatibilité vers aegis_bv.llvm_flags (mocking intact).
import sys
import aegis_bv.llvm_flags as _m
sys.modules[__name__] = _m
