"""Certified enclosure for standard-map-no-invariant-circles-above-greene-threshold (https://lefttosolve.com/physics/p/standard-map-no-invariant-circles-above-greene-threshold).
Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints ("p/q" or decimal strings).
Use rigorous arithmetic (fractions, mpmath.iv, explicit error bounds): floats are not trusted.
Python 3.12, standard library, NumPy and mpmath; no network; 10 minutes, one core, 2 GB."""
import json
from fractions import Fraction


def enclosure():
    """Return (lo, hi), exact rationals with lo <= quantity <= hi."""
    raise NotImplementedError("compute a rigorous enclosure of the quantity")


lo, hi = enclosure()
print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
