"""Width-22 right-edge certificate. Transition contraction adapted from
Interne52105110, open-math-agents PR 217812 (Apache-2.0).
"""

import json

import numpy as np


WIDTH = 22
P_NUM = 639
P_DEN = 1000
GRID = 10**6


def expected_increment(v, exact):
    """Upper bound on E[centered displacement + next v] in all old states."""
    w = v.size.bit_length() - 1
    length = w + 2
    den = P_DEN**2
    single = P_NUM * P_DEN
    double = den - (P_DEN-P_NUM)**2
    scale = GRID if exact else 1

    def mix(lo, hi, numerator):
        if exact:
            return ((den-numerator)*lo + numerator*hi + den-1)//den
        pr = numerator/den
        return (1-pr)*lo + pr*hi

    # f initially depends on the first w+2 Bernoulli outputs. Average
    # the unseen suffix of the new profile with the homogeneous tail law.
    half = GRID//2 if exact else 0.5
    f = np.empty(1 << length, dtype=v.dtype)
    marginal = v
    for k in range(length):
        if k >= 2:
            low,high = np.split(marginal,2)
            marginal = mix(low,high,double)
        future = np.tile(marginal,2) if k == 0 else marginal
        f[(1<<k)::(2<<k)] = half - k*scale + future
    # All first outputs are zero. The remaining failure count is geometric.
    tail = (den-double)*scale
    retreat = tail//double if exact else tail/double
    f[0] = half - length*scale - retreat + marginal[0]

    # Low bits represent unevaluated y's. High bits represent retained x's.
    # Replace y_j by x_(j-1), conditional on its two parents.
    for j in range(w+1,0,-1):
        src = f.reshape(-1,2,1<<j)
        dst = np.empty_like(src)
        low, high = src[:,0,:],src[:,1,:]
        if j == w+1:  # fictitious left tail of old process is filled
            dst[:,0,:] = mix(low,high,single)
            dst[:,1,:] = mix(low,high,double)
        else:
            dst[::2,0,:] = low[::2]
            dst[1::2,0,:] = mix(low[1::2],high[1::2],single)
            dst[::2,1,:] = mix(low[::2],high[::2],single)
            dst[1::2,1,:] = mix(low[1::2],high[1::2],double)
        f = dst
    # x_0=1 and y_0 has only one occupied parent.
    last = f.reshape(-1,2)[1::2]
    return mix(last[:,0],last[:,1],single)


def find_potential(width, initial):
    """Accelerate normalized value iteration by fitting residuals on sampled states."""
    v = np.tile(initial, (1 << width) // initial.size)
    rng = np.random.default_rng(31415)
    sample = np.r_[0, v.size-1, rng.integers(0, v.size, size=2048)]
    previous_updates = []
    previous_samples = []
    for iteration in range(150):
        u = expected_increment(v, False)
        difference = u - v
        if width == WIDTH and difference.max() < -0.00005:
            return v
        if width < WIDTH and np.ptp(difference) < 0.0001:
            return v
        u -= u[-1]
        residual = (u - v)[sample]
        if previous_updates:
            matrix = np.column_stack([r-residual for r in previous_samples])
            coefficients = np.linalg.lstsq(matrix, -residual, rcond=1e-7)[0]
            proposal = u.copy()
            for weight, old in zip(coefficients, previous_updates):
                proposal += weight * (old-u)
        else:
            proposal = u
        previous_updates = (previous_updates + [u])[-5:]
        previous_samples = (previous_samples + [residual])[-5:]
        v = proposal
    return v


def certify():
    candidate = find_potential(15, np.zeros(1))
    candidate = find_potential(WIDTH, candidate)
    assert np.isfinite(candidate).all() and np.max(np.abs(candidate)) < 1000
    witness = np.rint(candidate * GRID).astype(np.int64)
    upper = expected_increment(witness, True) - witness
    worst = int(upper.max())
    print(f"Maximum directed drift in millionths: {worst}", flush=True)
    assert worst < 0
    print(json.dumps({"interval": ["639/1000", "1"]}))


if __name__ == "__main__":
    certify()
