"""Right-edge supermartingale certificate for oriented bond percolation."""

import json

import numpy as np


WIDTH = 20
P_NUM = 1277
P_DEN = 2000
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


def certify():
    v = np.zeros(1<<WIDTH)
    for _ in range(250):
        u = expected_increment(v,False)
        if np.max(u-v) < -0.00006:
            break
        v = u-u[-1]
    assert np.isfinite(v).all() and np.max(np.abs(v)) < 1000
    # Floating point only proposes a potential. From here on, every
    # conditional expectation is rounded upwards on the integer grid.
    witness = np.rint(v*GRID).astype(np.int64)
    assert max(abs(int(witness.min())),abs(int(witness.max()))) <= 1000*GRID
    assert np.max(expected_increment(witness,True)-witness) < 0


if __name__ == "__main__":
    certify()
    print(json.dumps({"interval":[f"{P_NUM}/{P_DEN}","1"]}))
