"""Combined certified enclosure for the simple-cubic dimer entropy.

The lower-bound half is MarcinSiennicki's tuned weighted-slab certificate
(PR #258274), restricted to the cheaper circumference-12 cyclic section.
The upper-bound half is rough93's 31-position helical transfer certificate
(PR #250782). Search iterations only propose a witness; every inequality
entering the printed interval is checked outwardly in this file.
"""

"""Verified lower bound for simple-cubic dimer entropy from weighted slabs."""

import argparse
import itertools
import json
import math
import os
import sys
from fractions import Fraction

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np



class Transfer:
    def __init__(self,sites,dtype,exterior_bits=20):
        self.n = len(sites)
        self.sites = sites
        self.dtype = dtype
        self.scratch = np.empty(1 << exterior_bits,dtype=dtype)
        self.term = np.empty_like(self.scratch)
        self.plans = []
        for i,(m,b,edges) in reversed(tuple(enumerate(sites))):
            flip = self.n-1-i
            neighbors = [(self.n-1-j,dtype(w/128)) for j,w in edges]
            excluded = {flip,*(j for j,_ in neighbors)}
            external = [j for j in range(self.n) if j not in excluded]
            pinned = external[:max(0,len(external)-exterior_bits)]
            cases = sorted(itertools.product((0,1),repeat=len(neighbors)),key=sum)
            self.plans.append((flip,dtype(m/128),dtype(b/128),neighbors,pinned,cases))

    def apply(self,values):
        axes = values.reshape((2,)*self.n)
        for head,mono,bond,neighbors,pinned,cases in self.plans:
            for case in cases:
                index = [slice(None)]*self.n
                for bit,(neighbor,_) in zip(case,neighbors):
                    index[neighbor] = bit
                for tile in itertools.product((0,1),repeat=len(pinned)):
                    for bit,axis in zip(tile,pinned):
                        index[axis] = bit
                    index[head] = 0
                    vacant = axes[tuple(index)]
                    index[head] = 1
                    occupied = axes[tuple(index)]
                    buf = self.scratch[:vacant.size].reshape(vacant.shape)
                    term = self.term[:vacant.size].reshape(vacant.shape)
                    np.multiply(occupied,bond,out=buf)
                    if mono:
                        np.multiply(vacant,mono,out=term)
                        np.add(buf,term,out=buf)
                    index[head] = 0
                    for bit,(j,weight) in zip(case,neighbors):
                        if bit:
                            continue
                        index[j] = 1
                        neighbor = axes[tuple(index)]
                        if weight==1:
                            np.add(buf,neighbor,out=buf)
                        else:
                            np.multiply(neighbor,weight,out=term)
                            np.add(buf,term,out=buf)
                        index[j] = 0
                    occupied[:] = vacant
                    vacant[:] = buf


class PackedWitness:
    """Store each original positive binary32 exactly as 29 bits."""

    base = 80 << 23
    stride = 1 << 17

    def __init__(self,q):
        self.size = len(q)
        if self.size%self.stride:
            raise ValueError("a packed witness must be tile-aligned")
        self.low = np.empty((self.size,3),dtype=np.uint8)
        self.high = np.empty(self.size*5//8,dtype=np.uint8)
        for start in range(0,self.size,self.stride):
            stop = start+self.stride
            word = q[start:stop].view(np.uint32)
            if word.min()<self.base or word.max()>=self.base+(1<<29):
                raise ArithmeticError("witness outside the exact 29-bit range")
            raw = word-self.base
            for j in range(3):
                self.low[start:stop,j] = raw >> (8*j)
            hi = (raw >> 24).astype(np.uint8)
            planes = (hi[:,None] >> np.arange(5,dtype=np.uint8)) & 1
            self.high[5*start//8:5*stop//8] = np.packbits(planes.ravel(),bitorder="little")

    def __getitem__(self,region):
        start,stop = region.start,region.stop
        parts = np.unpackbits(self.high[start*5//8:stop*5//8],bitorder="little").reshape(-1,5)
        raw = ((parts << np.arange(5,dtype=np.uint8)).sum(axis=1,dtype=np.uint32) << 24)
        for j in range(3):
            raw |= self.low[region,j].astype(np.uint32) << (8*j)
        raw += self.base
        return raw.view(np.float32)


def compare(values,witness,bound,upper,n):
    dtype = values.dtype.type
    eps = Fraction(1,1 << (np.finfo(dtype).nmant+1))
    # One product plus at most four additions per layer and site.
    correction = (1-eps if upper else 1+eps)**(5*n)
    threshold = bound*correction
    outward = dtype(0 if upper else np.inf)
    gain = np.nextafter(dtype(float(threshold)),outward)
    exact_gain = Fraction.from_float(float(gain))
    if (upper and exact_gain>threshold) or (not upper and exact_gain<threshold):
        raise ArithmeticError("threshold rounded in the wrong direction")
    for start in range(0,len(values),1 << 17):
        tile = slice(start,min(start+(1<<17),len(values)))
        q = witness[tile]
        if q.min()<np.finfo(dtype).tiny or not np.isfinite(q.max()):
            raise ArithmeticError("non-normal witness component")
        image = values[tile]
        if image.min()<np.finfo(dtype).tiny or not np.isfinite(image.max()):
            raise ArithmeticError("non-normal propagated component")
        rhs = np.nextafter(gain*q,outward)
        if np.any(image>rhs if upper else image<rhs):
            return False
    return True


def exp_upper(x):
    term = total = Fraction(1)
    for i in range(1,101):
        term *= x/i
        total += term
    return total + term*x/101/(1-x/102)


def section(height,width,outer,weights):
    a,bx,by,c,d,ex,ez = weights
    result = []
    for y in range(width):
        side = y in outer
        for z in range(height):
            i = y*height+z
            top = z in (0,height-1)
            edges = []
            if z+1<height:
                edges.append((i+1,128+ez*side))
            if y+1<width:
                edges.append((i+height,128+by*top))
            result.append((a*top+(c if top else d)*side,128+bx*top+ex*side,edges))
    return result


def products(sites):
    weights = np.array([long/128 for _,long,_ in sites])
    groups = np.ones(1 << len(sites),dtype=np.float64)
    for i,w in enumerate(weights):
        groups.reshape(-1,2,1 << i)[:,1,:] *= w
    return groups


def cut(sites,removed):
    remaining = [i for i in range(len(sites)) if i not in removed]
    lookup = {i:j for j,i in enumerate(remaining)}
    sub = [(sites[i][0],sites[i][1],[(lookup[j],v) for j,v in sites[i][2] if j in lookup])
           for i in remaining]
    words = np.arange(1 << len(remaining),dtype=np.int32)
    old = np.zeros_like(words)
    for j,i in enumerate(remaining):
        old |= ((words >> j)&1) << i
    return sub,old


def tensor_power(h,w,weights,half,q,keep,steps,denominator):
    """Low-rank PSD power iteration for the sum of half-transfer channels."""
    root = np.sqrt(products(half))
    sources = []
    for seam in range(1 << h):
        rows = [z for z in range(h) if seam >> z & 1]
        remaining,masks = cut(half,{h*(w-1)+z for z in rows})
        weight = math.prod(1+weights[2]/128 if z in (0,h-1) else 1 for z in rows)
        sources.append((Transfer(remaining,np.float64,exterior_bits=14),masks,root[masks],weight))
    basis = (root*q).reshape(-1,1)
    basis /= np.linalg.norm(basis)
    amplitudes = np.ones(1)
    best = 0.0
    best_factors = None
    for i in range(steps+1):
        r = len(amplitudes)
        image = np.zeros((len(q),len(sources)*r),order="F")
        numerator = 0.0
        for s,(operator,masks,scale,weight) in enumerate(sources):
            block = image[:,s*r:(s+1)*r]
            for j in range(r):
                state = basis[masks,j]/scale
                operator.apply(state)
                block[masks,j] = scale*state
            coupled = basis.T@block
            numerator += weight*np.sum(coupled**2*amplitudes[:,None]*amplitudes[None,:])
            block *= np.sqrt(weight*amplitudes)[None,:]
        rayleigh = numerator/np.dot(amplitudes,amplitudes)
        if rayleigh>best:
            best = rayleigh
            best_factors = basis*np.sqrt(amplitudes)[None,:]/root[:,None]
        indicative = ""
        if denominator is not None:
            pressure = math.log(rayleigh/denominator)/4 - math.log(1501970)/28
            indicative = f", slab expression at baseline denominator {pressure:.12f}"
        print(f"tensor step {i}, rank {r}: {rayleigh:.12f}{indicative}",flush=True)
        if i==steps:
            break
        levels,rotation = np.linalg.eigh(image.T@image)
        retained = min(keep,np.count_nonzero(levels>levels[-1]*1e-14))
        amplitudes = levels[-retained:]
        basis = np.asfortranarray((image@rotation[:,-retained:])/np.sqrt(amplitudes)[None,:])
        amplitudes /= amplitudes[-1]
    return best,best_factors


def positive_radius(sites, steps, denominator, upper, packed=False):
    dtype = np.float32 if packed else np.float64
    t = Transfer(sites,dtype)
    q = np.ones(1 << len(sites),dtype=dtype)
    for _ in range(steps):
        t.apply(q)
        q /= q.max()
    if q.min()<512*np.finfo(dtype).tiny:
        raise ArithmeticError("witness outside safe normal range")
    saved = PackedWitness(q) if packed else q.copy()
    t.apply(q)
    lowest,highest = math.inf,0.0
    for i in range(0,len(q),1 << 17):
        selection = slice(i,i+(1 << 17))
        ratios = q[selection]/saved[selection]
        lowest = min(lowest,float(ratios.min()))
        highest = max(highest,float(ratios.max()))
    value = highest if upper else lowest
    unit = max(1,math.ceil(value*denominator*(1e-5 if packed else 1e-10)))
    scaled = math.ceil(value*denominator)+unit if upper else math.floor(value*denominator)-unit
    bound = Fraction(scaled,denominator)
    if not compare(q,saved,bound,upper,len(sites)):
        raise ArithmeticError("directed positive radius comparison failed")
    return bound


def squared_interval_sum(center,absolute,lower):
    total = Fraction()
    for x,r in zip(center.flat,absolute.flat,strict=True):
        if not (math.isfinite(x) and math.isfinite(r) and r>=0):
            raise ArithmeticError("invalid Rayleigh contraction")
        magnitude = abs(Fraction(float(x)))
        delta = Fraction(float(r)) / (1 << 32)
        if lower:
            base = max(Fraction(),magnitude-delta)
        else:
            base = magnitude+delta
        total += base*base
    return total


def contraction(left,diagonal,right):
    # Use explicit multiply and sum for the proof, and leave the BLAS
    # matrix routines to the numerical trial-vector construction.
    weighted = diagonal*right
    result = np.empty((left.shape[1],right.shape[1]))
    for i,vector in enumerate(left.T):
        result[i] = np.sum(vector[:,None]*weighted,axis=0,dtype=np.float64)
    return result


def wide_lower(weights,rank,steps):
    h,w = 4,4
    half = section(h,w,{0},weights)
    t = Transfer(half,np.float64)
    start = np.ones(1 << len(half))
    for _ in range(24):
        t.apply(start)
        start /= start.max()
    _,raw = tensor_power(h,w,weights,half,start,rank,steps,None)
    # From here on only the chosen dyadic factors matter. No property of
    # the power iteration, SVD, or vector orthogonality is assumed.
    q = np.asfortranarray(np.rint(raw*(1 << 24))/(1 << 24))
    absolute = np.abs(q)
    d = products(half)[:,None]
    gram = contraction(q,d,q)
    gram_abs = contraction(absolute,d,absolute)
    denominator = squared_interval_sum(gram,gram_abs,False)
    numerator = Fraction()
    for seam in range(1 << h):
        rows = [z for z in range(h) if seam >> z & 1]
        sites,masks = cut(half,{h*(w-1)+z for z in rows})
        operator = Transfer(sites,np.float64,exterior_bits=14)
        left = q[masks]
        left_abs = absolute[masks]
        values = left.copy(order="F")
        vals_abs = left_abs.copy(order="F")
        for j in range(values.shape[1]):
            operator.apply(values[:,j])
            operator.apply(vals_abs[:,j])
        block = contraction(left,d[masks],values)
        block_abs = contraction(left_abs,d[masks],vals_abs)
        weight = math.prod(1+Fraction(weights[2])/128 if z in (0,h-1) else 1 for z in rows)
        numerator += weight*squared_interval_sum(block,block_abs,True)
    if not denominator:
        raise ArithmeticError("zero compressed trial norm")
    return numerator/denominator


def cyclic(height,width,weights):
    sites = section(height,width,set(),weights)
    for z in range(height):
        sites[z][2].append((height*(width-1)+z,128+weights[2]*(z in (0,height-1))))
    return sites


def endpoint(p,q,c,width):
    limit = (p/q)**(width//2)/c
    sites = 2*width
    scale = 10**10
    low,high = 4400000000,4576000000
    if exp_upper(Fraction(sites*low,scale)) >= limit:
        raise ArithmeticError("the initial lower endpoint failed")
    while high-low>1:
        mid = (low+high)//2
        if exp_upper(Fraction(sites*mid,scale))<limit:
            low=mid
        else:
            high=mid
    return f"0.{low:010d}"



"""Simple cubic perfect matchings: a 31-position helical transfer.

The maximum growth occurs in the middle sectors by alternating-path
exchange. Each sweep is a product of positive shears on one fixed weight.
The final six sweeps include an explicit binary32 outward error factor,
followed by integer comparisons and a rational exponential lower sum.
The README proves the reductions and details the arithmetic contract.
"""

import math
import time
import numpy as np


def slices(d, s):
    # Consecutive runs on which changing the bit is an order translation.
    assert d.size == s.size and d.size
    br = np.flatnonzero((np.diff(d) != 1) | (np.diff(s) != 1)) + 1
    for l, h in zip(np.r_[0, br], np.r_[br, len(d)]):
        yield slice(d[l], d[h - 1] + 1), slice(s[l], s[h - 1] + 1)


class Axis:
    """List all words on one parity by population and then by numerical value."""

    def __init__(self, order):
        self.bit = {i: 1 << (len(order) - 1 - r) for r, i in enumerate(order)}
        w = np.arange(1 << len(order), dtype=np.int32)
        pop = np.bitwise_count(w)
        self.words = [w[pop == k] for k in range(len(order) + 1)]

    def local(self, w, i, j, s):
        a, b = self.bit[i], self.bit[j]
        v = self.words[w]
        d = np.flatnonzero((v & (a + b)) == (a if s else b))
        r = np.flatnonzero((v & (a + b)) == (b if s else a))
        return d, r

    def change(self, w, i, s):
        b = self.bit[i]
        d = np.flatnonzero((self.words[w] & b) == b * s)
        r = np.flatnonzero((self.words[w + 1 - 2 * s] & b) == b * (1 - s))
        return tuple(slices(d, r))


class Sweep:
    """Multiply by H or its conjugate by bit complementation."""

    def __init__(self, c, gaps, k):
        assert c % 2 == 1 and all(g % 2 == 0 and 0 < g < c for g in gaps)
        self.c = c
        self.k = k
        h = max(gaps)
        low = list(range(h))
        high = list(range(c - 1, c - h - 1, -1))
        order = list(dict.fromkeys(low + high + list(range(c))))
        ax = [Axis([i for i in order if i % 2 == p]) for p in range(2)]
        self.shapes = {}
        self.loc = {}
        self.cross = []
        for w in range(k + 1):
            if w >= len(ax[0].words) or k - w >= len(ax[1].words):
                continue
            self.shapes[w] = (len(ax[0].words[w]), len(ax[1].words[k - w]))
            for u in (0, 1):
                self.loc[w, u] = [
                    ax[u].local((w, k - w)[u], i, i - g, u)
                    for i in reversed(range(c))
                    if i % 2 == u
                    for g in gaps
                    if i >= g
                ]
        for i in reversed(range(c)):
            for g in gaps:
                if i >= g:
                    continue
                j = i + c - g
                even, odd = (i, j) if i % 2 == 0 else (j, i)
                for w in self.shapes:
                    if w + 1 in self.shapes:
                        ds = ax[0].change(w, even, 0)
                        es = ax[1].change(k - w, odd, 1)
                        self.cross.append((w, ds, es))
        assert sum(r * s for r, s in self.shapes.values()) == math.comb(c, k)
        self.ax = ax

    def fresh(self, dt=np.float32):
        return {w: np.ones(shape, dtype=dt) for w, shape in self.shapes.items()}

    def apply(self, v, flip):
        # Within each parity, apply all the non-wrapping subtractions of
        # gaps 10 and 2. Stripes avoid a full extra transpose buffer.
        for w, x in v.items():
            for u in (0, 1):
                mat = x.T if u else x
                width = max(1, 786432 // mat.shape[0])
                for z in range(0, mat.shape[1], width):
                    stripe = mat[:, z : z + width]
                    a = stripe.copy()
                    batch = max(1, 131072 // a.shape[1])
                    for d, s in self.loc[w, u]:
                        if flip:
                            d, s = s, d
                        for j in range(0, len(d), batch):
                            a[d[j : j + batch]] += a[s[j : j + batch]]
                    stripe[:] = a
                    del a
        # The remaining gates touch opposite parities. Slices are paired
        # in increasing order of the words with the changed bit erased.
        for w, ds, es in self.cross:
            left, right = v[w], v[w + 1]
            for a, b in ds:
                for t, u in es:
                    if flip:
                        right[b, u] += left[a, t]
                    else:
                        left[a, t] += right[b, u]


from fractions import Fraction as F
import json
import sys

C = 31
GAPS = (10, 2)
K = 15
STEPS = 6 * C
BASE = 80 << 23
CHUNK = 1 << 17


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def blocks(x):
    v = x.reshape(-1)
    for a in range(0, v.size, CHUNK):
        yield v[a : a + CHUNK]


def quantize(v):
    # Keep an exact 16-bit code for each positive dyadic q_i.
    saved = {}
    for w, x in v.items():
        s = np.empty(x.shape, dtype=np.uint16)
        for word, r in zip(blocks(x.view(np.uint32)), blocks(s), strict=True):
            check(
                int(word.min()) >= BASE and int(word.max()) <= (127 << 23),
                "seed out of range",
            )
            code = (word - BASE + 4096) >> 13
            check(int(code.max()) < 1 << 16, "seed encoding")
            r[:] = code
            word[:] = BASE + (code << 13)
        saved[w] = s
    return saved


def exact_ratio(v, saved):
    # Find max ceil(y_i / (2^97 q_i)). Only integer arithmetic here.
    bound = n = 0
    for w, x in v.items():
        check(x.shape == saved[w].shape, "shape")
        for raw, code in zip(blocks(x.view(np.uint32)), blocks(saved[w]), strict=True):
            check(
                int(raw.min()) >= 1 << 23 and int(raw.max()) < 255 << 23,
                "non-normal output",
            )
            z = BASE + (code.astype(np.uint32) << 13)
            diff = (raw >> 23).astype(np.int32) - (z >> 23).astype(np.int32) - 97
            check(int(diff.min()) >= 0 and int(diff.max()) <= 39, "shift range")
            a = ((raw & 0x7FFFFF) | 0x800000).astype(np.uint64)
            b = ((z & 0x7FFFFF) | 0x800000).astype(np.uint64)
            numer = a << diff.astype(np.uint64)
            bound = max(bound, int(((numer + b - 1) // b).max()))
            n += raw.size
    check(n == math.comb(C, K), "row coverage")
    return n, bound


def exp_lower(x):
    term = total = F(1)
    for j in range(1, 211):
        term *= x / j
        total += term
    return total


def verify_upper():
    start = time.monotonic()
    f = np.finfo(np.float32)
    check(f.nmant == 23 and f.maxexp == 128 and f.minexp == -126, "binary32 required")
    check(np.float32(1).view(np.uint32) == 127 << 23, "binary32 encoding")
    np.seterr(all="raise")
    op = Sweep(C, GAPS, K)
    v = op.fresh()
    for it in range(SEARCH_STEPS):
        op.apply(v, it % 2 == 0)
        scale = max(a.max() for a in v.values())
        for a in v.values():
            a /= scale
        if it % 4 == 1:
            print(
                "search",
                it + 1,
                round(time.monotonic() - start, 2),
                file=sys.stderr,
                flush=True,
            )
    saved = quantize(v)
    for it in range(6):
        op.apply(v, it % 2 == 0)
        print(
            "enclosure",
            it + 1,
            round(time.monotonic() - start, 2),
            file=sys.stderr,
            flush=True,
        )
    n, b = exact_ratio(v, saved)
    # Each of the 2*C shears in a sweep uses at most one rounded
    # nonnegative addition per output. Include a full ulp per shear.
    rho = (b << 97) * F(1 << 23, (1 << 23) - 1) ** (2 * STEPS)
    print(
        "rows",
        n,
        "dyadic factor",
        b,
        "diagnostic",
        math.log(float(rho)) / STEPS,
        file=sys.stderr,
        flush=True,
    )
    heuristic = math.log(float(rho)) / STEPS
    upper = f"{math.ceil(heuristic * 10**10 + 1) / 10**10:.10f}"
    check(rho <= exp_lower(STEPS * F(upper)), "upper comparison failed")
    # Schrijver's bound per vertex is (1/2) log(3125/1296).
    t = F(3125 - 1296, 3125 + 1296)
    lower = "0.4400758426"
    check(
        sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(20)) >= F(lower),
        "lower comparison",
    )
    return upper



SEARCH_STEPS = 26


def verify_lower():
    """Evaluate the tuned lower certificate with the 2x12 cyclic section."""
    w = (24.75, 20.75, 19.5, 39.5, 22.75, 25.25, 18)
    p = wide_lower(w, 32, 10)
    q = positive_radius(section(4, 6, {0, 5}, w), 25, 1000, True)
    c = positive_radius(cyclic(2, 12, w), 24, 1000, True, packed=False)
    print(f"lower radii P >= {float(p):.12f}, Q <= {q}, C <= {c}", file=sys.stderr, flush=True)
    return endpoint(p, q, c, 12)


if __name__ == "__main__":
    import gc
    lower = verify_lower()
    gc.collect()
    upper = verify_upper()
    print(json.dumps({"interval": [lower, upper]}), flush=True)
