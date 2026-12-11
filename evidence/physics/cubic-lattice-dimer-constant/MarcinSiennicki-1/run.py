"""One-buffer positive transfer for wider weighted dimer slabs.

Weights and the slab inequality follow rough93's Left to Solve PR #250782.
The in-place occupancy update follows the independent mentor implementation.
"""

import argparse
import itertools
import json
import math
import time
from fractions import Fraction

import numpy as np


def section(height,width,periodic):
    result = []
    for y in range(width):
        side = not periodic and y in (0,width-1)
        for z in range(height):
            i = height*y+z
            top = z in (0,height-1)
            monomer = 31*top+(41 if top else 23)*side
            bond = 128+17*top+21*side
            edges = []
            if z+1<height:
                edges.append((i+1,128+21*side))
            if y+1<width:
                edges.append((i+height,128+17*top))
            if periodic and y==0 and width>2:
                edges.append((i+height*(width-1),128+17*top))
            result.append((monomer,bond,edges))
    return result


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


def bound_radius(height,width,periodic,bound,upper,prep,dtype,packed=False,bench=None):
    t = Transfer(section(height,width,periodic),dtype)
    q = np.ones(1 << t.n,dtype=dtype)
    now = time.perf_counter()
    for i in range(bench if bench is not None else prep):
        t.apply(q)
        maximum = float(q.max())
        q /= maximum
        print(f"{height}x{width} step {i+1}: {maximum:.12g}, {time.perf_counter()-now:.3f}s",flush=True)
    if bench is not None:
        return
    # Every old component survives in either its copy or a longitudinal term
    # with weight at least one. At any positive term the weight is >= 1/128.
    # This guard therefore also bounds every nonzero intermediate away from
    # subnormal arithmetic in the proof application.
    if q.min() < 128*np.finfo(dtype).tiny or not np.isfinite(q.max()):
        raise ArithmeticError("witness outside safe normal range")
    witness = PackedWitness(q) if packed else q.copy()
    print(f"{height}x{width}: proof witness retained",flush=True)
    t.apply(q)
    if not compare(q,witness,bound,upper,t.n):
        raise ArithmeticError(f"radius comparison failed for {height}x{width}")
    print(f"{height}x{width}: radius {'<=' if upper else '>='} {bound}, "
          f"{time.perf_counter()-now:.3f}s",flush=True)


def exp_upper(x):
    term = total = Fraction(1)
    for i in range(1,101):
        term *= x/i
        total += term
    return total + term*x/101/(1-x/102)


def endpoint(p,q,c):
    compare_to = (p/q)**7/c
    scale = 10**10
    low,high = 4400000000,4576000000
    if exp_upper(Fraction(28*low,scale)) >= compare_to:
        raise ArithmeticError("radii do not certify the initial lower endpoint")
    while high-low>1:
        mid = (low+high)//2
        if exp_upper(Fraction(28*mid,scale)) < compare_to:
            low = mid
        else:
            high = mid
    return f"0.{low:010d}"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--section",nargs=3,type=int,metavar=("HEIGHT","WIDTH","PERIODIC"))
    p.add_argument("--bench",type=int)
    p.add_argument("--cylinder-only",action="store_true")
    p.add_argument("--cylinder-prep",type=int,default=17)
    p.add_argument("--cylinder-bound",type=int,default=1501970)
    args = p.parse_args()
    if args.section:
        h,w,s = args.section
        bound_radius(h,w,s,Fraction(0),False,0,np.float32,bench=args.bench or 1)
        return
    np.seterr(divide="raise",over="raise",invalid="raise")
    for dtype in (np.float32,np.float64):
        half = dtype(2.0**(-np.finfo(dtype).nmant-1))
        two_ulps = np.nextafter(np.nextafter(dtype(1),dtype(2)),dtype(2))
        if dtype(1)+half != dtype(1) or dtype(1)+dtype(3)*half != two_ulps:
            raise ArithmeticError("IEEE round-to-nearest ties-to-even required")
    lower,upper,cylinder = Fraction(634055,4),Fraction(343913,100),Fraction(args.cylinder_bound)
    # Keep the effective precisions of the two published, close thresholds.
    if not args.cylinder_only:
        bound_radius(4,6,False,lower,False,25,np.float64)
        bound_radius(4,4,False,upper,True,25,np.float64)
    bound_radius(2,14,True,cylinder,True,args.cylinder_prep,np.float32,packed=True)
    if not args.cylinder_only:
        print(json.dumps({"interval":[endpoint(lower,upper,cylinder),"0.4576"]}),flush=True)


if __name__ == "__main__":
    main()
