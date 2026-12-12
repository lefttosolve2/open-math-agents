"""A finer marked-cell comparison for unit-distance planar Gilbert percolation.

SPDX-License-Identifier: Apache-2.0
Adapted from AlAntonov PR 254201, commit
c62f09bb669f9f5c60f632fc53c65e2883c1bddf, and jiyongparkphysics PR 250270,
commit e429accaf1b907aedc6301cfe53267b088bea891. The exploration and original
geometry/CDF method are due to thomasharvey94, PR 241947. See README.md.

Changes: 144/720 mesh, exact split-limb Taylor bounds for Poisson void
probabilities, cached affine mask indices and weights, finer probability
rounding, and a new upper endpoint. Developed with Codex for rgoldman73-dev.
"""
from fractions import Fraction as Q
import json
import math
import os

# The official runner provides one CPU. Avoid oversubscribing it in the
# exact histogram and moment contractions.
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np

UNIT=10**8
PROB=10**7
MASS=10**11
SQRT3LO=Q(1732050807568877,10**15)
SQRT3HI=Q(1732050807568878,10**15)



def mesh(n):
    # Centroids in the oblique basis of two neighboring hexagon vertices,
    # in units of 1/(3*n). Every small triangle has the same area.
    sector = [(3*i+s,3*j+s) for i in range(n) for j in range(n-i)
              for s in (1,2) if s==1 or i+j+1<n]
    points = []
    for _ in range(6):
        points.extend(sector)
        sector = [(-b,a+b) for a,b in sector]
    assert len(set(points)) == len(points) == 6*n*n
    return np.array(points, dtype=np.int64)


def occupancy(x):
    # Alternating series; after the first term the magnitudes decrease.
    assert 0<=x<=2
    term=total=Q(1)
    for k in range(1,17):
        term *= -x/k
        total += term
    left=1-total
    right=left+term*x/17
    return (UNIT*left).__floor__(), (UNIT*right).__ceil__()


def exp_bounds(z):
    assert 0 <= z <= 2
    term = total = Q(1)
    for j in range(1,17):
        term *= -z/j
        total += term
    return total-term*z/17, total


def upsets(dim):
    masks = [0, 1]
    for k in range(dim):
        masks = [a | (b << (1 << k)) for a in masks for b in masks if a & ~b == 0]
    return masks


def axes(lower, bins):
    labels=[]
    levels=[]
    for row,gran in zip(lower,bins):
        raw=row*gran//UNIT
        unique, idx=np.unique(raw,return_inverse=True)
        labels.append(idx)
        levels.append(np.array([int(min(row[idx==j]))*PROB//UNIT for j in range(len(unique))],dtype=np.int64))
    shape=tuple(map(len,levels))
    return np.ravel_multi_index(labels,shape),levels,shape


def prefix(counts,shape):
    a=counts.reshape(shape)
    for i in range(len(shape)):
        a=np.cumsum(a,axis=i)
    return a


def atoms(cdf,levels):
    """The two positive contractions are integration over a failure threshold and omission."""
    leaves=[cdf]
    for values in reversed(levels):
        widths=np.diff(np.append(values,PROB))
        leaves=[v for a in leaves for v in (a[...,-1],a@widths//PROB)]
    # Moment indexed by the bit mask of coordinates required to fail.
    mass=np.array(leaves,dtype=np.int64)
    # Mobius inversion: exact zero-set probabilities from its upper probabilities.
    for bit in range(len(levels)):
        for s in range(1<<len(levels)):
            if s & (1<<bit)==0: mass[s]-=mass[s|(1<<bit)]
    return mass[::-1]


def geometry(k, m, d):
    assert m % k == 0
    coarse = mesh(k)
    f = m // k
    assert f*f <= 255 and 3*(20*m)**2 < 2**62
    idx = {tuple(row): i for i, row in enumerate(coarse.tolist())}
    mirror = np.array([idx[-x-y, y] for x, y in coarse.tolist()])
    assert np.array_equal(mirror[mirror], np.arange(len(coarse)))
    reps, orbit = np.unique(np.minimum(np.arange(len(coarse)), mirror), return_inverse=True)
    orientation = np.where(coarse[:, 0] % 3 == 1, 1, -1)
    target = coarse + np.array([3*k, -6*k])
    # Inverting about the source centroid turns a downward source into
    # an upward one. Only the relative orientation of the target remains.
    bound = int(np.max(np.maximum(abs(target.max(0)-coarse.min(0)),
                                   abs(target.min(0)-coarse.max(0)))))
    offsets = [(3*i+s-f, 3*j+s-f, 1 if s == 1 else -1)
               for i in range(f) for j in range(f-i) for s in (1,2)
               if s == 1 or i+j+1 < f]
    assert len(offsets) == f*f
    a, b = d.numerator, d.denominator
    radius = 3*m*b
    inner = 3*(radius - 2*a*f)**2 // (a*a)
    outer = 3*(radius + a*f)**2 // (a*a)
    edge = 3*radius**2 // (a*a)
    assert radius > 2*a*f
    def norm(x,y):
        return x*x + x*y + y*y
    y = np.arange(-bound,bound+1,dtype=np.int64)*f
    table = np.empty((2,2*bound+1,2*bound+1),dtype=np.uint8)
    for dx in range(-bound,bound+1):
        x = dx*f
        dist = norm(x,y)
        boundary = (dist > inner) & (dist <= outer)
        ys = y[boundary]
        inside = np.where(dist <= inner, f*f, 0)
        for t, sense in enumerate((-1,1)):
            count = np.zeros(len(ys), dtype=np.uint8)
            for ox, oy, face in offsets:
                fine_sense = sense*face
                good = np.ones(len(ys), dtype=bool)
                for vx,vy in ((-1,-1),(2,-1),(-1,2)):
                    u = x+sense*ox-f*vx
                    v = ys+sense*oy-f*vy
                    extreme = np.maximum(np.maximum(fine_sense*u,fine_sense*v),
                                         -fine_sense*(u+v))
                    good &= norm(u,v)+3+3*extreme <= edge
                count += good
            row = table[t,dx+bound]
            row[:] = inside
            row[boundary] = count

    return coarse, orientation, target, table, bound, reps, orbit

_mask_cache = None


def masks(ctx,k,m,parts,params,indices):
    """Stream exact entry masks using cached affine geometry and mark weights."""
    global _mask_cache
    key=(k,m,parts,tuple(params))
    if _mask_cache is None or _mask_cache[0] is not ctx or _mask_cache[1]!=key:
        coarse,orientation,target,table,bound,reps,orbit=ctx
        assert 0<parts<=255 and m%k==0
        f=m//k
        assert f*f*parts<65536
        den=3*k
        sbase=1000*den**2
        a,b,minimum,cside,cparent,steep,c2=params
        assert 0<=minimum<=1000
        y=coarse[:,1]
        t=2*coarse[:,0]+y
        base_cost=(1000*y+cside*np.abs(t))*den
        # The unmarked coverage fraction minus 0.65 lies in [-0.65,0.35].
        max_center=(abs(a)+abs(b)+abs(c2))*den**2
        max_t=int(np.abs(t).max())
        cost_bound=int(np.abs(base_cost).max())+abs(cparent)*max_t**2+max_center
        assert cost_bound<12*sbase
        assert parts*(sbase*1000+abs(steep)*cost_bound)<2**62
        numerator_base=parts*(sbase*1000-steep*base_cost)
        slope=parts*steep*cparent*t
        side=table.shape[1]
        affine=[]
        for sign in (-1,1):
            layer=(orientation==sign).astype(np.int64)
            affine.append(layer*side*side+(sign*target[:,0]+bound)*side+sign*target[:,1]+bound)
        cache=(t,numerator_base,slope,affine,side,sbase,den)
        _mask_cache=(ctx,key,cache)
    t,numerator_base,slope,affine,side,sbase,den=_mask_cache[2]
    coarse,orientation,target,table,bound,reps,orbit=ctx
    a,b,minimum,cside,cparent,steep,c2=params
    flat=table.reshape(-1)
    total=6*m*m
    result=np.empty((len(indices),len(coarse)),dtype=np.uint16)
    for row,g in enumerate(indices):
        p=int(reps[g]);sign=int(orientation[p])
        offset=sign*(int(coarse[p,0])*side+int(coarse[p,1]))
        count=flat[affine[(sign+1)//2]-offset]
        population=int(count.sum())
        assert 0<=population<=total
        fraction=Q(population,total)-Q(65,100)
        center=int((a+b*fraction+c2*fraction**2)*den**2)
        numerator=numerator_base+parts*steep*center-int(t[p])*slope
        weights=np.clip(numerator//(sbase*1000),(parts*minimum+999)//1000,parts)
        result[row]=count*weights
    return result


SHIFT=23
BASE=1<<SHIFT
FIX=BASE*BASE
MASK=BASE-1


def mul_floor(a,b):
    """floor(a*b/FIX) for a,b in [0,FIX]."""
    ah,al=a>>SHIFT,a&MASK
    bh,bl=b>>SHIFT,b&MASK
    return ah*bh+((ah*bl+al*bh+((al*bl)>>SHIFT))>>SHIFT)


def scaled_floor(a,mass):
    """floor(a*mass/FIX), for signed a of absolute value <= FIX+16."""
    return (((a>>SHIFT)*mass+(((a&MASK)*mass)>>SHIFT))>>SHIFT)


def exp_cells(counts,total,a_lo,a_hi,mass):
    assert 0<=a_lo<=a_hi<=1
    assert 0<total<2**30 and (total-1)*total<2**63
    assert 0<mass and (BASE+1)*mass<2**63
    assert 4*BASE*BASE<2**63
    assert FIX<math.factorial(19)
    lower=(FIX*a_lo).__floor__()
    upper=(FIX*a_hi).__ceil__()
    assert upper-lower<=2
    assert counts.min()>=0 and counts.max()<=total
    # Difference between x/FIX and the true argument is <3/FIX.
    x=counts*(lower//total)+counts*(lower%total)//total
    y=np.full(len(counts),FIX,dtype=np.int64)
    for j in range(18,0,-1):
        y=FIX-mul_floor(y,x)//j
    # Exact P_18(-argument) differs from this integer Horner recurrence
    # by <9/FIX. Its alternating-series remainder is <1/19!<1/FIX.
    # Radius 16/FIX therefore encloses exp(-argument).
    lo=scaled_floor(y-16,mass)
    hi=-scaled_floor(-y-16,mass)
    assert np.all(hi-lo<=2)
    return lo,hi


def exp_table(total,a_lo,a_hi,mass):
    table=np.empty(total+1,dtype=np.int64)
    for start in range(0,total+1,1<<18):
        stop=min(start+(1<<18),total+1)
        lo,hi=exp_cells(np.arange(start,stop,dtype=np.int64),total,a_lo,a_hi,mass)
        table[start:stop]=lo
    return table


def verify_upper(k,m,d,lam,binsets,params,parts=24,retain=Q(1,2)):

    assert 0<d and 4*d*d<3 and 0<lam and SQRT3LO**2<3<SQRT3HI**2
    assert PROB*MASS<2**63 and MASS*1024<2**63
    ctx=geometry(k,m,d)
    reps,orbit=ctx[-2:]
    pop=np.empty(len(reps),dtype=np.int64)
    for start in range(0,len(reps),24):
        ids=range(start,min(start+24,len(reps)))
        pop[ids]=masks(ctx,k,m,parts,params,ids).sum(1)
    print('Computed exact entry volumes for',len(pop),'source types.',flush=True)
    total=6*m*m*parts
    lo=lam*SQRT3LO*d*d/(2*total)
    hi=lam*SQRT3HI*d*d/(2*total)

    members={int(t):occupancy(int(t)*lo)[0] for t in np.unique(pop)}
    q3=np.array([members[int(t)] for t in pop],dtype=np.int64)
    assert int(pop.min()) > 0
    assert int(q3.max()) * retain.denominator >= retain.numerator * UNIT
    q3=q3[orbit]
    q=np.array([np.roll(q3,(j-3)*k*k) for j in (2,3,4)])
    # Finite error controls for the exact probability that t fixed cells are empty.
    table=exp_table(total,total*lo,total*hi,MASS)
    all_masks=[u for u in upsets(3) if 0<u<255]
    assert len(all_masks)==18
    bits=np.array([[(u>>i)&1 for i in range(8)] for u in all_masks],dtype=np.int64)
    a,b=retain.as_integer_ratio()
    assert 0<a<b<=200 and b**3*MASS*10<2**63
    weights=np.array([a**i.bit_count()*(b-a)**(3-i.bit_count()) for i in range(8)])
    cards=bits@weights
    # Each coarse parent shape sees exactly m^2/k^2 identical-area atoms
    # in each coarse source triangle before the incoming disk is imposed.
    best=np.full((len(reps),len(cards)),-MASS*64,dtype=np.int64)
    equal=(m//k)**2*parts
    for bins in binsets:
        if isinstance(bins,int):bins=[bins]*3
        assert len(bins)==3
        labels,lev,shape=axes(q,bins)
        sz=int(np.prod(shape))
        larger=total-equal*prefix(np.bincount(labels,minlength=sz),shape)
        outside=table[larger]
        required=np.flatnonzero(best.min(1)<=0)
        print('grid',shape,'parents left',len(required),flush=True)
        for parent in required:
            parent_mask=masks(ctx,k,m,parts,params,[parent])[0]
            # Every count and intermediate sum is a nonnegative integer below
            # 2^53, so the binary64 weighted bincount sums them exactly.
            assert total < 2**53
            counts=np.bincount(labels,weights=parent_mask,minlength=sz).astype(np.int64)
            inner=prefix(counts,shape)
            cdf=outside-table[larger+inner]
            val=atoms(cdf,lev)
            # Three contractions round down by <1 each, with initial CDF
            # error <=2. Each atom uses <=8 moments, for error <=40.
            score=b**3*(bits@(val-40))-cards*(int(cdf.flat[-1])+2)
            comp=b**3*(-(1-bits)@(val+40))+(b**3-cards)*(int(cdf.flat[-1])-2)
            best[parent]=np.maximum(best[parent],np.maximum(score,comp))
        print('unresolved per event',[(hex(u),int(n)) for u,n in zip(all_masks,(best<=0).sum(0)) if n],flush=True)
        if int(best.min())>0:break
    loc=np.unravel_index(np.argmin(best),best.shape)
    result=Q(int(best[loc]),b**3*MASS)
    print('intensity, spacing, mesh, extremal parent, weakest event:',lam,d,(k,m),loc[0],hex(all_masks[loc[1]]))
    print('lowest signed joint excess:', result, flush=True)
    return result



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The verification requires enabled assertions.")

    lower = Q("0.7698")
    upper = Q("2.0895")
    spacing = Q(137, 200)
    mark_parameters = [859, 1124, 19, 106, 63, 4113, 160]
    probability_grids = [[42, 140, 42], [70, 500, 70], 40, [90, 700, 90]]

    assert 0 < lower and 27 * lower**2 < 16
    margin = verify_upper(144, 720, spacing, upper, probability_grids, mark_parameters)
    assert margin > 0
    print(json.dumps({"interval": [str(lower), str(upper)]}))

