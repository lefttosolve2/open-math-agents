"""Enclosure for henon-map-topological-entropy (https://lefttosolve.com/physics/p/henon-map-topological-entropy).

h = h_top(H|K), H(x, y) = (1 + y - (7/5) x^2, (3/10) x), K = the points of R^2 with a bounded full orbit.

The program does NOT search for a new bound: a rigorous upper bound below log 2 would need a validated
Markov partition (open) and a lower bound above 0.46469 would need a covering-relation certificate
sharper than the published one.  It re-derives the two published ends of the enclosure:

  lower end  0.46469 : Newhouse, Berz, Grote, Makino, "Rigorous lower bounds for the topological entropy
                      of the Henon map" (2008) prove h > 0.46469 (covering relations, interval arithmetic).
  upper end  log 2   : Newhouse (1988) proves h <= log 2 for the Henon family with |b| small; here b = 3/10.

The only numeric ingredient is an exact rational enclosure of log 2 = 2*atanh(1/3):
    log 2 = 2 * sum_{k>=0} (1/3)^(2k+1) / (2k+1),
a series with positive terms, so its partial sums are lower bounds, and the remainder after N terms is
at most next_term / (1 - 1/9) (successive terms shrink by a factor < 1/9).  The program then checks, in
exact rational arithmetic, that 0.46469 < (lower bound of log 2) and (upper bound of log 2) < 0.6932:
hence both published ends lie inside [0.46469, 0.6932] and so does h.

No new computation of h is claimed.  Runs in milliseconds, one core, a few MB (standard library only).
"""
import json
from fractions import Fraction

LO = Fraction("0.46469")   # published lower bound h > 0.46469
HI = Fraction("0.6932")    # decimal upper end, above log 2


def log2_enclosure(n_terms=40):
    """Return (lo, hi) exact rationals with lo <= log 2 <= hi (atanh series, positive terms)."""
    lo = Fraction(0)
    for k in range(n_terms):
        lo += Fraction(1, 2 * k + 1) * Fraction(1, 3) ** (2 * k + 1)
    lo *= 2
    next_term = Fraction(1, 2 * n_terms + 1) * Fraction(1, 3) ** (2 * n_terms + 1)
    hi = 2 * (lo / 2 + next_term / (1 - Fraction(1, 9)))
    return lo, hi


def enclosure():
    """Return (lo, hi), exact rationals with lo <= h <= hi."""
    l2lo, l2hi = log2_enclosure()
    # log 2 is strictly above the published lower bound and strictly below the decimal upper end
    assert LO < l2lo, (LO, l2lo)
    assert l2hi < HI, (l2hi, HI)
    return LO, HI


lo, hi = enclosure()
print(json.dumps({"interval": [str(lo), str(hi)]}))
