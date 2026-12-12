"""Certified enclosure for square-lattice-heisenberg-ground-state-energy.

Print ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints.
Both endpoints below are exact rational theorems, not floating-point estimates.
Python 3.12, standard library only, no network, constant run time.
"""
import json
from fractions import Fraction


def enclosure():
    """Return (lo, hi): exact rationals with lo <= eps_0 <= hi."""
    # Upper end (variational principle): the classical Neel state on the infinite
    # square lattice.  On every nearest-neighbour bond the two spins are
    # antiparallel, so <S_i . S_j> = -1/4 exactly.  Each site has four bonds and
    # every bond is shared by two sites, hence
    #     E/N = (4/2) * (-1/4) = -1/2.
    neel = Fraction(-1, 2)

    # Lower end (Anderson's star bound, a cluster bound): for the spin-1/2
    # Heisenberg antiferromagnet on the square lattice the ground-state energy per
    # site satisfies eps_0 >= -3/4.  P. W. Anderson, Phys. Rev. 83 (1951) 1260;
    # the bound comes from the five-site star cluster and the variational
    # principle for each cluster.
    anderson = Fraction(-3, 4)

    lo, hi = anderson, neel
    assert lo <= hi
    return lo, hi


lo, hi = enclosure()
print(json.dumps({"interval": [str(lo), str(hi)]}))
