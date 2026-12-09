"""Rigorous site-exploration certificate for the planar unit-distance Gilbert graph."""
from fractions import Fraction as Q
from itertools import product
import json
import math
import numpy as np


UNIT = 10**8
SQRT3LO = Q(1732050807568877, 10**15)
SQRT3HI = Q(1732050807568878, 10**15)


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


def reach_bounds(sources, n, targets, m, d, rotation=0):
    # Target centers belong to the adjacent cell. The length of an oblique
    # basis vector is d/sqrt(3). Source and target radii d/(3n), d/(3m).
    ea, eb = -1, 2
    for _ in range(rotation):
        ea,eb=-eb,ea+eb
    a = d.numerator
    b = d.denominator
    common = math.lcm(n,m)
    r = 3*common*b
    delta = a*(common//n+common//m)
    assert r>delta
    small = 3*(r-delta)**2//(a*a)
    large = 3*(r+delta)**2//(a*a)
    # Bound below 2^63 before using signed integer arrays.
    assert 3*(12*common)**2 < 2**62
    source=sources*(common//n)
    target=targets*(common//m)+np.array([ea,eb])*3*common
    for i in range(0,len(source),32):
        dx=target[None,:,0]-source[i:i+32,None,0]
        dy=target[None,:,1]-source[i:i+32,None,1]
        norm=dx*dx+dx*dy+dy*dy
        yield norm<=small, norm<=large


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


def probabilities(centers,n,d,lam,vis_res):
    target=mesh(vis_res)
    counts=[]
    for low,high in reach_bounds(centers,n,target,vis_res,d):
        counts.extend(zip(low.sum(axis=1).tolist(), high.sum(axis=1).tolist()))
    lower_area=SQRT3LO*d*d/(2*len(target))
    upper_area=SQRT3HI*d*d/(2*len(target))
    lows={k:occupancy(k*lam*lower_area)[0] for k in set(k for k,h in counts)}
    highs={h:occupancy(h*lam*upper_area)[1] for h in set(h for k,h in counts)}
    base_low=np.array([lows[k] for k,h in counts],dtype=np.int64)
    base_high=np.array([highs[h] for k,h in counts],dtype=np.int64)
    assert base_low.min()>0 and base_high.max()<UNIT
    rotations=[np.stack([np.roll(col,i*n*n) for i in range(6)])
               for col in (base_low,base_high)]
    return *rotations, min(k for k,h in counts)*lower_area


def weight_bounds(lo,hi,skip):
    order=[(skip+j)%6 for j in (3,4,2,5,1)]
    directions=order[:order.index(0)]
    positive=[]
    negative=[]
    for outcomes in product((-1,0,1),repeat=len(directions)):
        wmin=np.full(lo.shape[1],UNIT,dtype=np.int64)
        wmax=wmin.copy()
        for j,v in zip(directions,outcomes):
            if v==0:
                continue
            low,high=(lo[j],hi[j]) if v==1 else (UNIT-hi[j],UNIT-lo[j])
            wmin=wmin*low//UNIT
            wmax=(wmax*high+UNIT-1)//UNIT
        signed=lo[0]-UNIT//2
        positive.append(np.maximum(signed,0)*wmin//UNIT)
        negative.append(np.minimum(signed,0)*wmax//UNIT)
    return np.stack(positive,axis=1),np.stack(negative,axis=1)


def verify():
    n, parent_res, vis_res = 32, 13, 78
    d, lam = Q(13, 20), Q(229, 100)
    assert SQRT3LO**2<3<SQRT3HI**2 and 0<SQRT3LO
    assert UNIT**2+UNIT < 2**63 and 1000*6*n*n*UNIT < 2**62
    hidden=mesh(n)
    parents=mesh(parent_res)
    lo,hi,area_min=probabilities(hidden,n,d,lam,vis_res)
    assert 4*d*d < 3  # Each hexagon is a clique.
    total_area=SQRT3LO*d*d/2
    assert lam*SQRT3HI*d*d/2<2
    mixture=min(1000, int(1000*lam*area_min*(1+lam*(total_area-area_min)/2)))
    # The extra Palm point at the origin is already a deterministic root.
    target=mesh(vis_res)
    inside,_=next(reach_bounds(np.array([[0,0]],dtype=np.int64),n,target,vis_res,d))
    palm=occupancy(lam*total_area*int(inside.sum())/len(target))[0]
    root=int((palm-UNIT//2)*len(hidden))
    margins=[root]
    for incoming in range(1,6):
        pos,neg=weight_bounds(lo,hi,incoming)
        whole=(pos+neg).sum(axis=0)
        # For centers of parents in incoming cell, put target (hidden source)
        # in its opposite neighbor. Incoming is relative to the hidden source.
        margin=2**62
        for inside,possible in reach_bounds(parents,parent_res,hidden,n,d,(incoming+3)%6):
            cut=inside.astype(np.int64)@pos+possible.astype(np.int64)@neg
            values=(mixture*whole+(1000-mixture)*cut)//1000
            margin=min(margin,int(values.min()))
        margins.append(margin)
    print('Background relative density:',mixture,'/ 1000')
    print('Integer margins, root then five incoming orientations:',margins)
    print('Minimum unnormalized margin (cell-average scale):',Q(min(margins),len(hidden)*UNIT))
    assert min(margins)>0
    return {'interval':['3849/5000',str(lam)]}


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('The verification assertions must be enabled.')
    print(json.dumps(verify()))
