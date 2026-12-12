"""A two-sided replacement-lens bound for the unit-range planar Gilbert graph.

The one-sided polar/three-chord transfer verifier is adapted from
thomasharvey94, commit d1f00881fa839df45d49f6c6bec6757956743efb, Apache-2.0.
The time-reversal argument and the doubled forward shell are documented in README.md.
"""
from fractions import Fraction as Q
import json
import math
import resource
import sys
import time
import zlib
import os

for name in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS",
             "MKL_NUM_THREADS","BLIS_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[name]="1"
import numpy as np

PI_LO=Q(3141592653589793,10**15)

PI_HI=Q(3141592653589794,10**15)

TRIG=10**8

VALUE=10**7

MAT=10**9

def cosines(k):
    # Fixed-point Taylor series with directed remainders, evaluated at a lower
    # argument. The cosine is 1-Lipschitz and every true argument is within 10^-15.
    scale=10**22
    lower=[]
    upper=[]
    for j in range(k+1):
        x=j*PI_LO/k
        xx=(x*x*scale).__floor__()
        lo=hi=termlo=termhi=scale
        for t in range(1,18):
            den=scale*(2*t-1)*2*t
            termlo=termlo*xx//den
            termhi=(termhi*(xx+1)+den-1)//den
            if t%2:
                lo-=termhi
                hi-=termlo
            else:
                lo+=termlo
                hi+=termhi
        tail=(termhi*(xx+1)+scale*35*36-1)//(scale*35*36)
        lo-=10**7
        hi+=tail+10**7
        lower.append(TRIG*lo//scale)
        upper.append((TRIG*hi+scale-1)//scale)
    lower[0]=upper[0]=TRIG
    lower[-1]=upper[-1]=-TRIG
    assert all(a>=b for a,b in zip(lower,lower[1:])) and all(a>=b for a,b in zip(upper,upper[1:]))
    return np.array(lower),np.array(upper)

def polar_tables(n,h,k):
    lo,hi=cosines(k)
    half=np.empty((n,h),dtype=np.int64)
    angle=np.empty((n,n),dtype=np.int64)
    for i in range(1,n+1):
        for j in range(1,h+1):
            num=4*h*h*i*i + n*n*j*j -4*h*h*n*n
            den=4*h*i*n*j
            need=-((-TRIG*num)//den)
            half[i-1,j-1]=max(0,np.searchsorted(-lo,-need,side='right')-1)
        for j in range(1,n+1):
            num=n*n-i*i-j*j
            den=2*i*j
            if i+j<=n:
                angle[i-1,j-1]=0
            else:
                need=TRIG*num//den
                angle[i-1,j-1]=min(k,np.searchsorted(-hi,-need,side='left')+1)
    return half,angle,lo,hi

def sign_planes(b,s,k,cos_hi):
    assert k%s==0
    active=(2*s+2)//3
    fine=np.arange(active+1)*(k//s)
    ca=cos_hi[fine[:-1]]
    start=fine[:-1,None]+fine[None,:-1]
    end=fine[1:,None]+fine[None,1:]
    distance=lambda t:np.minimum(t,2*k-t)
    same=np.maximum(cos_hi[distance(start)],cos_hi[distance(end)])
    separation=np.maximum(np.abs(fine[:-1,None]-fine[None,:-1])-k//s,0)
    opposite=cos_hi[separation]
    dim=b*active
    planes=np.empty((b,2,dim,(dim+7)//8),dtype=np.uint8)
    radii=np.arange(b,dtype=np.int64)
    for current in range(b):
        block=np.empty((b,active,b,active),dtype=np.uint8)
        for previous in range(b):
            counts=np.zeros((b,active,active),dtype=np.int8)
            for third in (same,opposite):
                possible=np.zeros_like(counts,dtype=bool)
                for ra in (previous,previous+1):
                    for rb in (current,current+1):
                        for rc in (radii,radii+1):
                            diag=((ra*ra+rb*rb+rc*rc-b*b)*TRIG)[:,None,None]
                            score=diag+2*ra*rb*ca[None,:,None]+2*rb*rc[:,None,None]*ca[None,None,:]
                            score+=2*ra*rc[:,None,None]*third[None,:,:]
                            possible |= score>0
                counts+=possible
            block[previous]=counts.transpose(1,0,2)
        mask=block.reshape(dim,dim)
        planes[current,0]=np.packbits(mask&1,axis=1)
        planes[current,1]=np.packbits(mask>>1,axis=1)
    return planes,active

def extra_tables(n,h,k,ticks,lo):
    # Here rho=j/(2h) exceeds 1/2. One neighbour has visibility
    # radius 1-rho. The other has ordinary unit visibility.
    inner=np.empty((n,ticks),dtype=np.int64)
    outer=np.empty_like(inner)
    for i in range(n):
        for step in range(ticks):
            j=h+1+step
            def width(r,clip):
                if r==0:
                    return 0 if clip else k
                num=(4*h*h*r*r+4*h*n*n*(j-h) if clip
                     else 4*h*h*r*r+n*n*j*j-4*h*h*n*n)
                den=4*h*r*n*j
                need=-((-TRIG*num)//den)
                return max(0,np.searchsorted(-lo,-need,side='right')-1)
            inner[i,step]=min(width(i,True),width(i+1,True))
            outer[i,step]=width(i+1,False)
    return inner,outer

def phi_table(limit=8192):
    """Round the integrated even Taylor upper bound outward."""
    result=[]
    for i in range(limit+1):
        t=Q(i,4096)
        term=total=Q(1)
        for k in range(1,7):
            term *= -t/(k+1)
            total += term
        result.append((total*VALUE).__ceil__())
    return np.array(result,dtype=np.int64)

def area_group(first,second,weights,k,steps):
    """Sum inner angular overlaps from one group of radial rings."""
    n=len(second)
    m=len(steps)
    stride=k//m
    indices=np.broadcast_to(np.arange(n)[:,None],(n,len(weights)))
    p=first+second
    q=np.abs(first-second)
    intercept=np.zeros((n,m+1),dtype=np.int64)
    slope=np.zeros_like(intercept)
    intercept[:,0]=((p-k)*weights).sum(axis=1)
    slope[:,0]=-int(weights.sum())
    for offset,sign in ((p-k,1),(q-k,-1),(k-p,1)):
        start=np.clip(-(offset//stride),0,m)
        np.add.at(intercept,(indices,start),sign*weights*offset)
        np.add.at(slope,(indices,start),sign*weights)
    return intercept[:,:m].cumsum(axis=1)+slope[:,:m].cumsum(axis=1)*steps

def tables(density,n,h,m,bands,ticks,width,k=4096):
    assert k%m==0 and m%bands==0 and 0<density<1
    assert ticks[0]==0 and list(ticks)==sorted(set(ticks)) and 0<=ticks[-1]<=h
    half,angle,lo,hi=polar_tables(n,h,k)
    # polar_tables allows one extra tick beyond the first upper cosine
    # below the requested threshold. The first such tick already works.
    assert angle.max()<k
    angle=np.maximum(angle-1,0)
    assert TRIG*n*n<2**62
    radial=np.arange(1,n+1,dtype=np.int64)
    a,b=radial[:,None],radial[None,:]
    survives=a+b>n
    threshold=TRIG*(n*n-a*a-b*b)//(2*a*b)
    assert np.all(hi[angle[survives]]<=threshold[survives])
    # The final two groups remain available even at the largest cutoff.
    stops=sorted(set(ticks+[min(h,ticks[-1]+max(2,h//10)),
                             min(h,ticks[-1]+max(4,h//4))]))
    inner,outer=extra_tables(n,h,k,stops[-1],lo)
    loss=np.zeros((len(ticks),len(stops)-1),dtype=np.int64)
    for t,cut in enumerate(ticks):
        for group in range(t,min(t+3,len(stops)-1)):
            rings=np.arange(h+stops[group]+1,h+stops[group+1]+1,dtype=np.int64)
            # At outer radius j/(2h), the possible competing Voronoi cap
            # has half-angle at most acos((h+cut)/j). Round the angle upward.
            thresholds=TRIG*(h+cut)//rings
            angles=np.searchsorted(-hi,-thresholds,side='left')
            assert np.all(hi[angles]<=thresholds)
            loss[t,group]=np.sum(2*angles*(2*rings-1))
    phi=phi_table()
    steps=np.arange(m,dtype=np.int64)*(k//m)
    coefficient=(2**32*density*PI_LO*4096/(8*h*h*k)).__floor__()
    scale=2**30
    f=density*PI_HI*MAT/(n*n*k*VALUE)
    factors=np.array([((2*i+1)*f*scale).__ceil__() for i in range(n)],dtype=np.int64)
    active=(2*bands+2)//3
    largest=(k//bands*VALUE*int(factors.max())+scale-1)//scale
    datatype=np.uint16 if largest<2**16 else np.uint32
    # Each transfer row depends on its incoming radial bin. Store independent
    # blocks losslessly; a product only needs the current block and cutoff.
    chunks=[]
    max_sum=0
    local=np.empty((len(ticks),width,n,active),dtype=datatype)
    for i in range(n):
        full=area_group(half[i],half,np.arange(1,2*h,2,dtype=np.int64),k,steps)
        length=np.clip(angle[i,:,None]-steps,0,k//m)
        shells=[]
        for start,stop in zip(stops,stops[1:]):
            weights=np.arange(2*(h+start)+1,2*(h+stop),2,dtype=np.int64)
            shells.append(area_group(inner[i,start:stop],outer[:,start:stop],weights,k,steps))
        for index,stop in enumerate(ticks):
            if index:
                full+=2*shells[index-1]
            area=full.copy()
            for group in range(index,min(index+3,len(shells))):
                # Remove at most the competing angular cap on every shell,
                # then discard any negative group lower bound.
                area+=2*np.maximum(0,shells[group]-loss[index,group])
            assert area.min()>=0 and int(area.max())*coefficient<2**62
            xbin=np.minimum(area*coefficient//2**32, len(phi)-1)
            assert xbin.max()<len(phi)
            raw=(length*phi[xbin]).reshape(n,bands,m//bands).sum(axis=2)[:,:active]
            assert int(raw.max())*int(factors.max())+scale<2**62
            band=(raw*factors[:,None]+scale-1)//scale
            assert band.max()<=largest<2**32
            if index:
                band=np.minimum(band,local[index-1,i%width])
            local[index,i%width]=band
            if index==0:
                max_sum=max(max_sum,2*int(band.sum(dtype=np.int64)))
        if i%width==width-1:
            chunks.append(tuple(zlib.compress(block.tobytes(),1) for block in local))
    assert len(chunks)==n//width
    return chunks,datatype,max_sum,lo,hi

def verify(density,n,h,m,b,s,ticks,iterations=22):
    assert n%b==0 and iterations>0
    lo,hi=cosines(4096)
    planes,active=sign_planes(b,s,4096,hi)
    dim=b*active
    width=n//b
    chunks,datatype,max_sum,lo_check,hi_check=tables(density,n,h,m,s,ticks,width)
    assert np.array_equal(lo,lo_check) and np.array_equal(hi,hi_check)
    assert width<256 and dim<65536
    eligible=np.zeros((b,n,active),dtype=np.uint8)
    assert len(ticks)<=256
    cos_low=lo[(np.arange(active)+1)*(4096//s)][None,None,:]
    radius_older=np.arange(b,dtype=np.int64)[:,None,None]*(n//b)
    radius_new=np.arange(n,dtype=np.int64)[None,:,None]
    # Once |a+b|^2>1 for lengths <=1, each partial derivative with
    # respect to a length is positive, including when cos(turn)<0.
    # Thus a lower-corner result above the cutoff certifies the whole box.
    score=(radius_older**2+radius_new**2)*TRIG+2*radius_older*radius_new*cos_low
    for t,cap in enumerate(ticks[1:],start=1):
        cutoff=Q((h+cap)**2*n*n*TRIG,h*h).__ceil__()
        selection=score>=cutoff
        eligible[selection]=t
    del score
    print("cutoff eligibility", np.bincount(eligible.ravel()).tolist(), flush=True)
    applications=[]
    for block in range(b):
        into=slice(block*width,(block+1)*width)
        labels=eligible[:,into,:].transpose(1,0,2).reshape(width,dim)
        pieces=[]
        for group in np.unique(labels):
            row,col=np.nonzero(labels==group)
            active_columns=np.unique(col)
            positions=np.searchsorted(active_columns,col)
            tiles=[]
            for start in range(0,len(active_columns),256):
                stop=min(start+256,len(active_columns))
                use=(positions>=start)&(positions<stop)
                tiles.append((active_columns[start:stop],row[use].astype(np.uint8),
                              col[use].astype(np.uint16),(positions[use]-start).astype(np.uint8)))
            pieces.append((group,tiles))
        applications.append(pieces)
    del eligible
    print("compressed transfer bytes",sum(len(block) for group in chunks for block in group),
          flush=True)

    def apply(vector,exact):
        result=np.empty_like(vector)
        for B,pieces in enumerate(applications):
            for group,tiles in pieces:
                block=np.frombuffer(zlib.decompress(chunks[B][group]),dtype=datatype)
                batch=block.reshape(width,n,active).astype(vector.dtype)
                if not exact:
                    batch /= 2*MAT
                integral=(batch*vector[B][None,:,:]).reshape(width,b,width,active).sum(axis=2)
                integral=integral.reshape(width,dim)
                for columns,rows,locations,positions in tiles:
                    mask=np.unpackbits(planes[B,0,columns],axis=1,count=dim)
                    mask+=2*np.unpackbits(planes[B,1,columns],axis=1,count=dim)
                    y=integral@mask.astype(vector.dtype).T
                    result[locations.astype(np.intp)//active,B*width+rows.astype(np.intp),locations%active]=y[rows,positions]
        return result

    v=np.ones((b,n,active),dtype=np.float64)
    for _ in range(iterations):
        y=apply(v,False)
        assert np.isfinite(y).all() and y.max()>0
        v=y/y.max()
    witness=np.maximum(1,np.ceil(v*10**8)).astype(np.int64)
    del v,y
    assert witness.min()>=1
    def exact_image(vector):
        assert int(vector.min()) >= 0 and max_sum*int(vector.max()) < 2**62
        base=10**4
        high,low=vector//base,vector%base
        assert max_sum*max(int(high.max()),int(low.max())) < 2**53
        result=base*apply(high.astype(np.float64),True).astype(np.int64)
        result+=apply(low.astype(np.float64),True).astype(np.int64)
        return result
    lhs=exact_image(witness)
    rhs=2*MAT*witness
    denom=10**9
    # Return one rational upper bound for every lhs/rhs, without multiplying
    # large transfer rows by denom in machine arithmetic. Propose the bound
    # in floating point, then check every exact cross product in limbs.
    ratio=float(np.max(lhs/rhs))
    top=math.ceil(denom*ratio)+1
    assert 0<top<2*denom and int(rhs.max())<2**62
    assert (denom-1)*top<2**63
    assert int(rhs.max()//denom)*top+top<2**63
    coarse=(rhs//denom)*top
    rem=(rhs%denom)*top
    cap=coarse+rem//denom
    assert np.all(lhs<=cap)
    print("Maximum row quotient at most",f"{top}/{denom}",
          "minimum exact slack against one",int((rhs-lhs).min()),flush=True)
    return Q(top,denom)

def verify_pi():
    def atan_bounds(q):
        lower=sum((Q((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(16)),Q(0))
        return lower,lower+Q(1,33*q**33)
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    assert PI_LO <= 16*a-4*d <= 16*b-4*c <= PI_HI


def audit_shells():
    """Compare the optimized angular sum with intersection of literal arcs."""
    k=24
    centers=np.arange(0,k,3)
    lower=np.array([0,4,10,16,24],dtype=np.int64)
    upper=np.array([[24,14,12,5,0],[5,18,3,23,6],[20,8,16,2,19]],dtype=np.int64)
    weights=np.array([1,3,5,7,9],dtype=np.int64)
    reported=area_group(lower,upper,weights,k,centers)
    for row,widths in enumerate(upper):
        for col,turn in enumerate(centers):
            sep=k-int(turn)
            total=0
            for a,b,w in zip(lower,widths,weights):
                # All arc endpoints are integer ticks. Each unit interval's
                # midpoint decides its inclusion exactly on the circle.
                overlap=0
                for j in range(2*k):
                    midpoint=2*j+1
                    d0=min(midpoint,4*k-midpoint)
                    gap=abs(midpoint-2*sep)
                    d1=min(gap,4*k-gap)
                    overlap+=int(d0<=2*a and d1<=2*b)
                total+=int(w)*overlap
            assert total==int(reported[row,col])




# Independent constructive upper checker, pinned source described in README.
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
PROB=10**6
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

def masks(ctx,k,m,parts,params,indices):
    coarse, orientation, target, table, bound, reps, orbit = ctx
    N=6*m*m
    den=3*k
    sbase=1000*den**2
    assert 0<parts<=255 and 3*(20*m)**2 < 2**62
    y=coarse[:,1]
    t=2*coarse[:,0]+y
    a,b,minimum,cside,cparent,steep,c2=params
    result=np.empty((len(indices),len(coarse)),dtype=np.uint16)
    for row,g in enumerate(indices):
        p=reps[g]
        delta=orientation[p]*(target-coarse[p])+bound
        direction=(orientation==orientation[p]).astype(np.intp)
        count=table[direction,delta[:,0],delta[:,1]]
        fraction=Q(int(count.sum()),N)-Q(65,100)
        center=int((a+b*fraction+c2*fraction**2)*den**2)
        cost=(1000*y+cside*np.abs(t))*den+cparent*t[p]*t
        assert np.abs(cost-center).max()<12*sbase
        assert parts*(12000*12*sbase+1000*sbase)<2**62
        weights=np.clip(parts*(sbase*1000-steep*(cost-center))//(sbase*1000),
                        (parts*minimum+999)//1000,parts)
        assert int(count.max())*parts<65536
        result[row]=count*weights
    return result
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
    big=10**20
    base_lo=(big*exp_bounds(hi)[0]).__floor__()
    base_hi=(big*exp_bounds(lo)[1]).__ceil__()
    el=eh=big
    table=np.empty(total+1,dtype=np.int64)
    for t in range(total+1):
        v=el*MASS//big
        assert (eh*MASS+big-1)//big-v <= 2
        table[t]=v
        el=el*base_lo//big
        eh=(eh*base_hi+big-1)//big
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
        if int(best.min())>0:break
    loc=np.unravel_index(np.argmin(best),best.shape)
    result=Q(int(best[loc]),b**3*MASS)
    print('intensity, spacing, mesh, extremal parent, weakest event:',lam,d,(k,m),loc[0],hex(all_masks[loc[1]]))
    print('lowest signed joint excess:', result, flush=True)
    return result




def lower_result():
    if not __debug__:
        raise RuntimeError("Run the checker with assertions enabled.")
    start=time.monotonic()
    verify_pi()
    audit_shells()
    base_density=Q(83,100)
    rho=verify(base_density,720,192,1024,45,128,[0,6,12,21,34,52,77,108],iterations=11)
    lower=Q((base_density*10**6/rho).__floor__()-1,10**6)
    assert base_density<=lower and rho*lower<base_density
    print("certified contraction at claimed intensity",rho*lower/base_density)
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print("wall seconds",round(time.monotonic()-start,2),"CPU seconds",round(time.process_time(),2),
          "peak RSS bytes",rss if sys.platform=="darwin" else 1024*rss)
    return lower


def upper_result():
    if not __debug__:
        raise RuntimeError("The verification requires enabled assertions.")

    upper = Q("2.092")
    spacing = Q(137, 200)
    mark_parameters = [859, 1124, 19, 106, 63, 4113, 160]
    probability_grids = [40, [42, 140, 42], [54, 200, 54], [70, 500, 70]]

    margin = verify_upper(96, 480, spacing, upper, probability_grids, mark_parameters)
    assert margin > 0
    return upper

if __name__ == "__main__":
    lower=lower_result()
    upper=upper_result()
    print(json.dumps({"interval":[str(lower),str(upper)]}))
