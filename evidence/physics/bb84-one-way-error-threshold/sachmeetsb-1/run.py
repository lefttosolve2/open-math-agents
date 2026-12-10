"""Integer certificate for a binomially correlated encoder at symmetric BB84 error 33/250."""
import json
from math import comb, isqrt

import numpy as np

M = 256
FACTOR_SCALE = 2**50
S = FACTOR_SCALE**2
SUPPORT = [(k - 3, comb(8, k)) for k in range(9)]  # bias z/16, mass w/256


def sqrt_up(n):
    floor = isqrt(n)
    return floor + (floor*floor < n)


def bob_upper():
    denominator = 256 * 8000**M
    masses = []
    for j in range(M + 1):
        masses.append(sum(w * (4000+184*z)**(M-j) * (4000-184*z)**j for z,w in SUPPORT))
    # For each weight j, ceil the whole binomially weighted affinity term in ticks.
    return sum(isqrt((S*comb(M,j))**2 * masses[j]*masses[M-j] // denominator**2) + 1
               for j in range(M+1))


def sector(ell, limit):
    degree = M-2*ell
    dim = min(limit,degree+1)
    binoms = [comb(degree,i) for i in range(dim)]
    max_power = 2*(dim-1)
    moments = [sum(w*(256-z*z)**ell * z**k for z,w in SUPPORT)*16**(max_power-k)
               for k in range(max_power+1)]
    factor = S*(comb(M,ell)-(comb(M,ell-1) if ell else 0))*33**ell*217**(M-ell)
    denominator = 250**M * 256**(ell+1) * 16**max_power
    ticks = np.empty((dim,dim), dtype=object)
    for i in range(dim):
        for j in range(i,dim):
            k = i+j
            entry = sum(comb(i,r)*comb(degree-i,j-r)*moments[k-2*r]
                        for r in range(max(0,k-degree), i+1))
            square = ((entry*factor)**2 * 33**k * binoms[i]) // (denominator**2 * 217**k * binoms[j])
            magnitude = isqrt(square)
            ticks[i,j] = ticks[j,i] = magnitude if entry >= 0 else -magnitude
    return ticks


def root_bound(ticks):
    # Floating point proposes F. Integers certify the positive matrix G = F F^T.
    vals, vecs = np.linalg.eigh(np.array(ticks,dtype=float)/S)
    factor = np.rint(vecs*np.sqrt(np.sqrt(np.maximum(vals,0)))*FACTOR_SCALE).astype(np.int64).astype(object)
    gram = factor @ factor.T  # units of 1/S
    dim = len(gram)
    residual = gram @ gram - ticks*S
    # Every entry of ticks/S differs from its exact target by at most 1/S.
    delta = max(sum(abs(x) for x in row) for row in residual) + dim*S
    even_odd = sum(x*x for x in gram[::2,1::2].flat)
    return sqrt_up(even_odd) + sqrt_up(dim*delta)


def main():
    trace_lower = offdiag_squared = 0
    for ell in range(90):
        block = sector(ell,28)
        trace_lower += block.trace()  # nonnegative diagonal truncated down
        offdiag_squared += root_bound(block)**2
    assert 0 <= trace_lower <= S
    error = sqrt_up(3*(S-trace_lower)*S)
    norm = sqrt_up(offdiag_squared) + error
    # C_E >= 1 - 4*norm^2/S^2; C_B <= bob_upper()/S.
    gap_num = S*S - 4*norm**2 - bob_upper()*S
    assert gap_num * 10000 > 3*S*S  # stronger than the strict sign required
    print(json.dumps({"interval":["33/250","1/2"]}))


if __name__ == "__main__":
    main()
