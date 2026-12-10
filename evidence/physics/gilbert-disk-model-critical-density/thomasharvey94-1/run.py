"""Offline rational Gilbert graph certificate. Run with Python 3.12 and NumPy."""
from fractions import Fraction as Q
import json
import math
import os

# The official runner provides one CPU. Avoid oversubscribing it in the
# floating-point witness proposal before exact integer verification.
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
        levels.append(np.array([min(row[idx==j])*PROB//UNIT for j in range(len(unique))],dtype=np.int64))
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


def entry_counts(k, m, d):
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
    entry = np.empty((len(reps),len(coarse)),dtype=np.uint8)
    for i,p in enumerate(reps):
        delta = orientation[p]*(target-coarse[p])+bound
        direction = ((orientation == orientation[p])).astype(np.intp)
        entry[i] = table[direction,delta[:,0],delta[:,1]]
    return entry, orbit


def verify_upper(k,m,d,lam,binsets):
    assert 0<d and 4*d*d<3 and 0<lam and SQRT3LO**2<3<SQRT3HI**2
    assert PROB*MASS<2**63 and MASS*1024<2**63
    entry,orbit=entry_counts(k,m,d)
    total=6*m*m
    lo=lam*SQRT3LO*d*d/(2*total)
    hi=lam*SQRT3HI*d*d/(2*total)
    pop=entry.sum(1)
    members={int(t):occupancy(int(t)*lo)[0] for t in np.unique(pop)}
    q3=np.array([members[int(t)] for t in pop])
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
    cards=bits.sum(axis=1)
    # Each coarse parent shape sees exactly m^2/k^2 identical-area atoms
    # in each coarse source triangle before the incoming disk is imposed.
    best=np.full((len(entry),len(cards)),-MASS*64,dtype=np.int64)
    equal=(m//k)**2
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
            counts=np.zeros(sz,dtype=np.int64)
            np.add.at(counts,labels,entry[parent])
            inner=prefix(counts,shape)
            cdf=outside-table[larger+inner]
            val=atoms(cdf,lev)
            # Three contractions round down by <1 each, with initial CDF
            # error <=2. Each atom uses <=8 moments, for error <=40.
            score=8*(bits@(val-40))-cards*(int(cdf.flat[-1])+2)
            comp=8*(-(1-bits)@(val+40))+(8-cards)*(int(cdf.flat[-1])-2)
            best[parent]=np.maximum(best[parent],np.maximum(score,comp))
        if int(best.min())>0:break
    loc=np.unravel_index(np.argmin(best),best.shape)
    result=Q(int(best[loc]),8*MASS)
    print('intensity, spacing, mesh, extremal parent, weakest event:',lam,d,(k,m),loc[0],hex(all_masks[loc[1]]))
    print('lowest signed joint excess:',result,float(result),flush=True)
    return result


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


def phi_upper():
    out=[]
    for i in range(4097):
        x=Q(i,4096)
        term=total=Q(1)
        for s in range(1,7):
            term*=-x/(s+1)
            total+=term
        out.append((total*VALUE).__ceil__())
    return np.array(out,dtype=np.int64)


def sign_counts(b,s,k,cos_hi):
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
    result=np.empty((b,b,active,b,active),dtype=np.int8)
    radii=np.arange(b,dtype=np.int64)
    for previous in range(b):
        for current in range(b):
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
            result[current,previous]=counts.transpose(1,0,2)
    return result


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


def enhanced(n,h,k,m,lam,bands,ticks):
    half,angle,clo,chi=polar_tables(n,h,k)
    inner,outer=extra_tables(n,h,k,ticks,clo)
    phi=phi_upper()
    angle_steps=np.arange(m,dtype=np.int64)*(k//m)
    weights=np.broadcast_to(np.arange(1,2*(h+ticks),2,dtype=np.int64),(n,h+ticks))
    ridx=np.broadcast_to(np.arange(n)[:,None],weights.shape)
    area_factor=int(2**32*lam*PI_LO*4096/(8*h*h*k))
    f=lam*PI_HI*MAT/(n*n*k*VALUE)
    scale=2**30
    factors=np.array([((2*j+1)*f*scale).__ceil__() for j in range(n)],dtype=np.int64)
    T=np.empty((n,n,bands),dtype=np.int64)
    for i in range(n):
        s=np.concatenate((half[i]+half,inner[i]+outer),axis=1)
        z=np.concatenate((abs(half[i]-half),abs(inner[i]-outer)),axis=1)
        intercept=np.zeros((n,m+1),dtype=np.int64)
        slope=np.zeros_like(intercept)
        intercept[:,0]=((s-k)*weights).sum(axis=1)
        slope[:,0]=-(h+ticks)**2
        for offset,sign in ((s-k,1),(z-k,-1),(k-s,1)):
            first=np.clip(-(offset//(k//m)),0,m)
            np.add.at(intercept,(ridx,first),sign*weights*offset)
            np.add.at(slope,(ridx,first),sign*weights)
        area=intercept[:,:m].cumsum(1)+slope[:,:m].cumsum(1)*angle_steps
        assert area.min()>=0 and int(area.max())*area_factor<2**62
        xbin=area*area_factor//2**32
        assert xbin.max()<=4096
        sizes=np.clip(angle[i,:,None]-angle_steps,0,k//m)
        w=(sizes*phi[xbin]).reshape(n,bands,m//bands).sum(2)
        for j in range(n):
            for l in range(bands):
                T[i,j,l]=(int(w[j,l])*int(factors[j])+scale-1)//scale
    return T


def accept_extension(n,b,s,h,ticks,active,lo):
    # Lower bound |a+b|^2 with interval arithmetic; loss is safe.
    A=np.arange(b)[:,None,None]*(n//b)
    B=np.arange(n)[None,:,None]
    angle=lo[(np.arange(active)+1)*(4096//s)][None,None,:]
    cross=np.where(angle>=0,A*B,(A+n//b)*(B+1))*angle
    score=(A*A+B*B)*TRIG+2*cross
    # Python integers in comparison to avoid int64 multiplication overflow.
    cutoff=Q((h+ticks)**2*n*n*TRIG,h*h).__ceil__()
    return score>=cutoff


def verify_lower(lam,n,h,m,b,s,ticks):
    lo,hi=cosines(4096)
    T=enhanced(n,h,4096,m,lam,s,0)
    S=enhanced(n,h,4096,m,lam,s,ticks)
    sign=sign_counts(b,s,4096,hi)
    active=sign.shape[2]
    T=T[:,:,:active].copy()
    S=np.minimum(T,S[:,:,:active])
    eligible=accept_extension(n,b,s,h,ticks,active,lo)
    width=n//b
    def apply(v,T,S):
        out=np.empty_like(v)
        for B in range(b):
            ii=slice(B*width,(B+1)*width)
            mask=sign[B].reshape(b*active,b*active).astype(v.dtype)
            vs=v[B][None,:,:]
            def transfer(U):
                rows=(U[ii]*vs).reshape(width,b,width,active).sum(2)
                return (rows.reshape(width,b*active)@mask.T).reshape(width,b,active).transpose(1,0,2)
            out[:,ii,:]=np.where(eligible[:,ii,:],transfer(S),transfer(T))
        return out
    weights=np.ones((b,n,active),dtype=float)
    tf=T.astype(float)/(2*MAT)
    sf=S.astype(float)/(2*MAT)
    for _ in range(22):
        w=apply(weights,tf,sf)
        assert np.all(np.isfinite(w)) and w.max()>0
        weights=w/w.max()
    v=np.maximum(1,np.ceil(weights*10**8)).astype(np.int64)
    assert int(v.min()) >= 1
    assert 2*int(T.sum(axis=(1,2)).max())*int(v.max())<2**62
    a=apply(v,T,S)
    c=2*MAT*v
    print('Worst ratio',np.max(a/c),'minimum slack',int((c-a).min()),flush=True)
    if np.all(a<c):
        # Four unnormalised majorant steps avoid the poor prefactor from
        # dividing the constant vector directly by the smallest witness entry.
        unit=10**7
        w=np.full_like(v,unit)
        for _ in range(4):
            assert 2*int(T.sum(axis=(1,2)).max())*int(w.max()) < 2**62
            w=(apply(w,T,S)+2*MAT-1)//(2*MAT)
        assert int(w.max())*int(v.max())+unit*int(v.max()) < 2**62
        prefactor=int(((w*int(v.max())+unit*v-1)//(unit*v)).max())
        for intensity in (Q(13,20), Q(3,4)):
            assert intensity < lam
            area=PI_HI*Q((h+ticks)**2,4*h*h)
            def one_minus_exp(x):
                term=Q(1)
                series=term
                for j in range(1,15):
                    term *= -x/j
                    series += term
                return 1-series, 1-series+term*x/15
            shrink=(one_minus_exp(intensity*area)[1] /
                    one_minus_exp(lam*area)[0])
            # Round upwards to one part in 10,000 for short replay values.
            q=Q((shrink*10000).__ceil__(),10000)
            assert 0 < q < 1
            distance=6
            bound=(intensity*PI_HI)**2 * prefactor*q**(distance-2)
            while bound>Q(1,100):
                distance+=1
                bound*=q
            print('Palm reach probability <= 0.01: intensity, distance, prefactor, q',
                  intensity,distance,prefactor,q,flush=True)
    return bool(np.all(a<c))



def verify_pi():
    # Machin's identity follows from the tangent addition law, with both
    # sides lying in (0,pi/2). Consecutive alternating sums bracket arctan.
    def atan_bounds(q):
        partial = sum((Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(16)), Q(0))
        return partial, partial + Q(1, 33*q**33)
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    assert PI_LO <= 16*a - 4*d <= 16*b - 4*c <= PI_HI


if __name__ == '__main__':
    verify_pi()
    lower = Q(823, 1000)
    upper = Q(219, 100)
    assert verify_lower(lower, 512, 128, 256, 32, 64, 13)
    margin = verify_upper(78, 390, Q(137, 200), upper,
                          [25, [42, 180, 42], [32, 900, 32],
                           [120, 160, 120], [90, 2000, 90]])
    assert margin > 0
    print(json.dumps({'interval': [str(lower), str(upper)]}))
