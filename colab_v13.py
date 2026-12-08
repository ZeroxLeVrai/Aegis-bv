"""Alias de compatibilité V17 → colab_setup (Aegis-bv V18)."""
import sys
import colab_setup as _m
sys.modules[__name__] = _m
