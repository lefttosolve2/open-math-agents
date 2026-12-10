"""Full-space Couette stability certificate. No input files or third-party packages."""
import json
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

R = F("269.64")
K = 9
N = 48
BUFFER = 14
SCALE = 1 << 80
DELTA = F(1, 10000)
SLOPE = 7
STRAIN = 4
PROFILES = [
    tuple(map(F, ('1.0', '-0.03', '-1.38', '-1.51'))),
    tuple(map(F, ('1.0', '0.1645', '-1.539', '-1.3154'))),
    tuple(map(F, ('1.0', '0.2499', '-1.2455', '-1.2054'))),
    tuple(map(F, ('1.0', '0.3886', '-0.9078', '-0.9693'))),
    tuple(map(F, ('1.0', '0.428', '-0.7457', '-0.9601'))),
    tuple(map(F, ('1.0', '0.63724', '-0.62019', '-0.76097'))),
]
# Profile, h, c, s, outgoing radius (zero denotes final decay).
STAGES = [
    (0, '0', '0.12633', '19.65', '0.1034'),
    (0, '15.1252', '0.0836465', '10.99906', '0.09463'),
    (0, '20.1827', '0.0730867', '9.71444', '0.09056'),
    (0, '23.0731', '0.0673171', '9.0667', '0.08801'),
    (0, '25.0677', '0.0634288', '8.65011', '0.08613'),
    (0, '26.624', '0.0604421', '8.34125', '0.08458'),
    (1, '27.7905', '0.0560696', '7.5277', '0.08217'),
    (1, '29.9165', '0.0518155', '7.07085', '0.07957'),
    (1, '32.2902', '0.0471158', '6.58253', '0.07639'),
    (1, '35.2384', '0.0413412', '6.00995', '0.07193'),
    (1, '39.2517', '0.0335746', '5.30441', '0.0646'),
    (2, '42.7826', '0.0211353', '3.49381', '0.05078'),
    (2, '48.4353', '0.0082901', '2.8216', '0.02345'),
    (3, '41.6191', '0.0015907', '0.85571', '0.00834'),
    (4, '36.2268', '0.0011741', '0.68239', '0.00684'),
    (5, '35.9327', '0', '0', '0'),
]


def require(test, message):
    if not test:
        raise ArithmeticError(message)


class Box:
    """Closed interval with endpoints in units 1/SCALE."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        if not isinstance(b, Box):
            b = box(b)
        return Box(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Box):
            b = box(b)
        lo, hi = self.lo, self.hi
        l2, h2 = b.lo, b.hi
        products = (lo*l2, lo*h2, hi*l2, hi*h2)
        return Box(min(products)//SCALE, -((-max(products))//SCALE))

    __rmul__ = __mul__


@lru_cache(None)
def box(q):
    q = F(q)*SCALE
    return Box(q.numerator//q.denominator, -((-q.numerator)//q.denominator))


ZERO = box(0)


def atan_inv(d):
    terms = [F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(39)]
    return Box(box(sum(terms[:-1])).lo, box(sum(terms)).hi)


PI = 16*atan_inv(5)-4*atan_inv(239)
ALPHA = PI*F(2000, 1659)


@lru_cache(None)
def leg(n):
    """Monomial coefficients of Legendre P_n(z)."""
    if n == 0:
        return (F(1),)
    if n == 1:
        return (F(0), F(1))
    a = [F(0)]+[v*F(2*n-1,n) for v in leg(n-1)]
    for j,v in enumerate(leg(n-2)):
        a[j] -= F(n-1,n)*v
    return tuple(a)


@lru_cache(None)
def prim(n, r):
    """Legendre coefficients of I^r P_n for r=0,1,2, I in y."""
    if r == 0:
        return {n:F(1)}
    out = {}
    for j,c in prim(n,r-1).items():
        require(j >= 1, 'primitive touched P0')
        for m,sign in ((j+1,1),(j-1,-1)):
            out[m] = out.get(m,F(0))+sign*c/(4*j+2)
    return out


@lru_cache(None)
def zpower(n,r,d):
    if d == 0:
        return prim(n,r)
    out = {}
    for j,c in zpower(n,r,d-1).items():
        for m,mul in ((j+1,j+1),(j-1,j)):
            if mul:
                out[m] = out.get(m,F(0))+c*mul/(2*j+1)
    return out


@lru_cache(None)
def moment(i,r,j,t,d=0):
    """Integral (I^r P_i) z^d (I^t P_j) dy, interval from exact rational."""
    a = zpower(i,r,d)
    return box(sum(a.get(n,0)*c/(2*n+1) for n,c in prim(j,t).items()))


def truncated(i,r,j,t,cut):
    a = prim(i,r)
    return box(sum(a.get(n,0)*c/(2*n+1) for n,c in prim(j,t).items() if n<cut))


def deriv(p):
    return [2*j*p[j] for j in range(1,len(p))]


def norm2(p):
    return sum(a*b/F(i+j+1) for i,a in enumerate(p) for j,b in enumerate(p)
               if (i+j)%2 == 0)


def monomial(n,r):
    out = [F(0)]*(n+r+1)
    for m,c in prim(n,r).items():
        for j,x in enumerate(leg(m)):
            out[j] += c*x
    return out


def horner(p,x):
    v = ZERO
    for c in reversed(p):
        v = x*v+c
    return v


# W(z) = pi_approx*z*(1-z^2)*(1-.645 z^2+.166 z^4-.022 z^6).
# 3.1416 is an intentional rational coefficient of W.
W = [F(0)]*10
for j,c in enumerate((F(1), F(-645,1000), F(166,1000), F(-22,1000))):
    v = F(31416,10000)*c
    W[1+2*j] += v
    W[3+2*j] -= v
WP = deriv(W)


@lru_cache(None)
def stream_polys(profile):
    real,imag = [F(0)]*8, [F(0)]*8
    for n,c in enumerate(profile,2):
        poly = real if n%2 == 0 else imag
        sign = (1,1,-1,-1)[(n-2)%4]
        for j,v in enumerate(monomial(n,2)):
            poly[j] += c*sign*v
    return real,imag


@lru_cache(None)
def strain_weights(profile):
    """Complex symmetric strain entries as pairs of real polynomials."""
    fr,fi = stream_polys(profile)
    fp,fq = deriv(fr),deriv(fi)
    d = ([-ALPHA*v for v in fq],[ALPHA*v for v in fp])
    def shear(p):
        pp = deriv(deriv(p))+[F(0)]*2
        return [(x+ALPHA*ALPHA*y)*F(1,2) for x,y in zip(pp,p)]
    return ((d,(shear(fr),shear(fi))),
            ((shear(fr),shear(fi)),([-v for v in d[0]],[-v for v in d[1]])))


@lru_cache(None)
def constants(profile):
    fr,fi = stream_polys(profile)
    require(ALPHA.hi < 4*SCALE and PI.lo > 3*SCALE, 'pi range')
    mass = box(norm2(deriv(fr))+norm2(deriv(fi))) + ALPHA*ALPHA*(norm2(fr)+norm2(fi))
    for j in range(512):
        x = Box(box(F(j,256)-1).lo,box(F(j+1,256)-1).hi)
        w = horner(WP,x)
        require(max(-w.lo,w.hi)<=SLOPE*SCALE,'background slope')
        sq = ZERO
        for row in strain_weights(profile):
            for entry in row:
                for p in entry:
                    val = horner(p,x)
                    sq += val*val
        require(sq.hi<=STRAIN**2*SCALE,'test strain norm')
    print('Checked the test profiles and their uniform derivative bounds.',flush=True)
    return mass


@lru_cache(None)
def weighted(i,r,j,t,poly):
    return sum((c*moment(i,r,j,t,d) for d,c in enumerate(poly)
                if c.lo or c.hi),ZERO)


def freeze(p):
    return tuple(c if isinstance(c,Box) else box(c) for c in p)


WPOLY = freeze(WP)


@lru_cache(None)
def strainpoly(profile):
    return tuple(tuple(tuple(freeze(p) for p in pair) for pair in row) for row in strain_weights(profile))


def signed_real(v,phase):
    phase %= 4
    return v if phase==0 else -v if phase==2 else ZERO


@lru_cache(None)
def basic(k,i,j):
    """Real entries of G, D, projected D, Hermitian shear production, L0."""
    ph = j-i
    if k==0:
        return (signed_real(moment(i,1,j,1),ph),
                signed_real(moment(i,0,j,0),ph),signed_real(moment(i,0,j,0),ph),ZERO,ZERO)
    b = k*ALPHA
    b2 = b*b
    g = signed_real(moment(i,1,j,1)+b2*moment(i,2,j,2),ph)
    d0 = moment(i,0,j,0)
    d = signed_real(d0+2*b2*moment(i,1,j,1)+b2*b2*moment(i,2,j,2),ph)
    dp = d if max(i,j)<N-4 else signed_real(d0+2*b2*truncated(i,1,j,1,N-1)
                          +b2*b2*truncated(i,2,j,2,N-2),ph)
    # <ui1,uj2> with phases i^{n-2}
    shear = signed_real(b*moment(i,1,j,2),ph-1)
    shearT = signed_real(b*moment(j,1,i,2),-ph-1)
    prod = (shear+shearT)*F(1,2)
    adv = signed_real(b*F(1,2)*(moment(i,1,j,1,1)+b2*moment(i,2,j,2,1)),ph-1)
    return g,d,dp,prod,adv-shear


@lru_cache(None)
def shear_weight(k,i,j):
    ph = j-i
    b = k*ALPHA
    x = signed_real(b*weighted(i,1,j,2,WPOLY),ph-1)
    y = signed_real(b*weighted(j,1,i,2,WPOLY),-ph-1)
    return (x+y)*F(1,2)


@lru_cache(None)
def rank_rows(k,re,profile):
    pp = [p*((-1)**(n-2) if k<0 else 1) for n,p in enumerate(profile,2)]
    rows = {}
    for j in range(2,N):
        gj,lj = ZERO,ZERO
        for n,p in enumerate(pp,2):
            g,d,_,_,a = basic(k,n,j)
            gj += p*g
            lj += p*(re*a-d)
        rows[j] = gj,lj
    return rows


@lru_cache(None)
def neighbor(k,i,j,profile):
    """Row k+1, column k, indices i,j; multiplication by complex strain."""
    ph = j-i
    result = ZERO
    for a in range(1+(k+1!=0)):
        for b in range(1+(k!=0)):
            scale = box(1)
            if a:
                scale = scale*((k+1)*ALPHA)
            if b:
                scale = scale*(k*ALPHA)
            phase = (ph+a-b)%4
            # Re(i^phase * (real+i imaginary))
            part = phase%2
            sign = (1,-1,-1,1)[phase]
            poly = strainpoly(profile)[a][b][part]
            result += sign*scale*weighted(i,1+a,j,1+b,poly)
    return result


def eps(j):
    return (1+F(4*(K-1),2*j-3))/(2*j-1)


def charges(re,cap,c,s,delta):
    edge = re*cap*STRAIN
    base = re*(1+abs(c)*SLOPE)/2+s/2+delta
    norm = base+3*edge
    require(((K*ALPHA)*(K*ALPHA)-base-2*edge).lo>0,'horizontal tail')
    require(norm*eps(N)**2<F(1,2),'vertical tail')
    return edge, 2*(norm*eps(N)*eps(N-BUFFER))**2


class LowerMatrix:
    """Symmetric integer matrix in upper-row dictionaries."""
    def __init__(self,n):
        self.rows = [{} for _ in range(n)]
        self.loss = [0]*n

    def add(self,i,j,v):
        if j<i:
            i,j = j,i
        if v.lo or v.hi:
            self.rows[i][j] = self.rows[i].get(j,0)+v.lo
            loss = v.hi-v.lo
            self.loss[i] += loss
            if i!=j:
                self.loss[j] += loss

    def certify(self):
        rows = self.rows
        # Symmetric entry radii are paid for by a row-sum diagonal.
        for i,row in enumerate(rows):
            row[i] = row.get(i,0)-self.loss[i]
        smallest = None
        for i,row in enumerate(rows):
            pivot = row.pop(i,0)
            require(pivot>0,f'nonpositive pivot at {i}: {pivot}/{SCALE}')
            smallest = pivot if smallest is None else min(smallest,pivot)
            links = sorted((j,v) for j,v in row.items() if v)
            # Each floored Schur product costs less than one grid unit.
            # Subtracting the number of active neighbors bounds its row sum.
            for l,(j,a) in enumerate(links):
                target = rows[j]
                target[j] -= len(links)
                for t in range(l,len(links)):
                    k,b = links[t]
                    target[k] = target.get(k,0)-a*b//pivot
            row.clear()
        return smallest


def head(re,ks,h,c,s,cap,constant,delta,profile):
    edge,buffer = charges(re,cap,c,s,delta)
    indices = {k:range(1 if k==0 else 2,N) for k in ks}
    order = [(k,n) for k in ks for n in indices[k]]
    ix = {v:i for i,v in enumerate(order)}
    # With zero forcing the constant coordinate is independent.
    augmented = bool(c and 0 in ks)
    last = len(ix)
    m = LowerMatrix(last+augmented)
    if augmented:
        m.add(last,last,constant)
    force = [s*v for v in W]
    for j,v in enumerate(deriv(WP)):
        force[j] += v
    for k in ks:
        for i in indices[k]:
            if k==0 and augmented:
                f = sum((v*moment(i,1,0,0,j) for j,v in enumerate(force)),ZERO)
                m.add(ix[k,i],last,signed_real(-c*f*F(1,2),2-i))
            for j in range(i,min(N,i+BUFFER+1)):
                g,_,dp,prod,_ = basic(k,i,j)
                z = dp+re*prod-(s/2+delta)*g
                if re and c and k:
                    z -= re*c*shear_weight(k,i,j)
                if abs(k)==K-1:
                    z -= edge*g
                if h and abs(k)==1:
                    gr,lr = rank_rows(k,re,profile)[i]
                    gs,ls = rank_rows(k,re,profile)[j]
                    z += h/2*(gr*ls+gs*lr+s*gr*gs)
                if i==j and i>=N-BUFFER:
                    z -= box(buffer/F(2*i+1))
                m.add(ix[k,i],ix[k,j],z)
            if cap and re and k+1 in indices:
                for j in indices[k+1]:
                    if abs(i-j)<=BUFFER:
                        m.add(ix[k,i],ix[k+1,j],re*cap*neighbor(k,j,i,profile))
    return m.certify()


def main():
    require(K >= 2 and BUFFER >= 14 and N-BUFFER >= 3 and N >= 16,
            "polynomial support and cutoff hypotheses")
    require(all(len(profile)==4 for profile in PROFILES), "profile degree")
    ks = list(range(1-K,K))
    zero = F(0)
    # Independent energy-method range. The same spectral lemma has h=c=s=0.
    piv = min(head(F(886,5),[k],zero,zero,zero,zero,ZERO,DELTA,PROFILES[0]) for k in range(K))
    print(f'Plain energy through Re=177.2, least integer pivot {piv}.',flush=True)
    incoming = zero
    for num,row in enumerate(STAGES,1):
        profile = PROFILES[row[0]]
        mass = constants(profile)
        # Rational upper bound on sqrt(Gphi/2).
        den = 10**9
        root = F(1+isqrt(mass.hi*den**2//(2*SCALE)),den)
        require((2*root**2-mass).lo>=0,'moment square root')
        h,c,s,out = map(F,row[1:])
        require(h>=0 and (F(1,2)-h*mass).lo>0,'quadratic coercivity')
        require(incoming>0 or h==0,'missing incoming radius')
        cap = h*incoming*root
        delta = DELTA if not out else zero
        constant = ZERO
        if out:
            require(s>0 and out>F(1,10**6),'invalid outgoing radius')
            constant = s/2*((1-h*mass)*(out-F(1,10**6))**2-c**2*norm2(W))
            require(constant.lo>0,'absorbing constant')
        else:
            require(num==len(STAGES) and s==0 and c==0,'invalid decay stage')
        pivots = [head(v,ks,h,c,s,cap,constant,delta,profile) for v in (zero,F(R))]
        print(f'Stage {num} at Re parameters 0 and {R}: least integer pivots {pivots}.',flush=True)
        incoming = out
    require(STAGES and incoming==0,'missing decay stage')
    print(json.dumps({'interval':['0',str(F(1,R))]}))


if __name__=='__main__':
    main()
