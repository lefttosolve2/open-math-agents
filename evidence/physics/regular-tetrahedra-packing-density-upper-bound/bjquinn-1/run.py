"""Rational certificate for empty volume in regular tetrahedron packings."""
import json
from functools import lru_cache
from fractions import Fraction as Q
from math import factorial, isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("Certificate inequality failed")


A, B = Q("0.1959132"), Q("0.1959133")
P, U = Q("3.1415926535897"), Q("3.1415926535899")


def angles():
    def atan(x, n):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))

    def cos(x, n):
        return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n))

    # Alternating enclosures in Machin's formula and in cos.
    u, v = Q(1, 5), Q(1, 239)
    require(P < 16*atan(u, 12)-4*atan(v, 13))
    require(U > 16*atan(u, 13)-4*atan(v, 12))
    require(cos(2*U*A, 10) > Q(1, 3) > cos(2*P*B, 11))
    require(Q(578, 1000)**2 > Q(1, 3))
    require((6*U*Q(75, 1000))**2 < 2)


def three():
    require(B < Q(".195914"))
    require(3*Q(".57")**2 < 1 and 24 < 25)
    def cap(a):
        return (2-3*a+a**3)/4
    require(cap(Q(".57")) < Q(".224"))
    plus, minus = Q(".16882"), Q(".04220")
    require((2*P*plus)**2*8 > 9)
    require((8*U*minus)**2*8 < 9)
    require(1-Q(16,25)-Q(16,25)/8 > Q(1,4))
    # Increase the positive strip width over each interval, decrease loss.
    N = 10000
    worst = 0
    for j in range(N//2):
        a, b = Q(j,N),Q(j+1,N)
        stop=min(1,5*b)
        def F(t):
            return 5*b*t-t*t/2-5*b*t**3/6+t**4/8
        M=cap(a)/2+plus*(F(stop)-F(a))-minus*max(0,Q(4,5)-5*b)**2
        worst=max(worst,M)
    require(cap(Q(1,2)) < Q(".224"))
    print("Upper bound on tilted wedge, millionths",int(worst*10**6)+1)
    require(worst<Q(".224"))
    require(1-B-Q(1,2)-Q(".224")>Q(".08"))
    print("At most three pieces leave at least 8 percent empty")


C=10**8
S=10**12
PI=3141592653590


def angle_table():
    tab=[]
    for k in range(33):
        z=Q(k,32)
        base=0
        if z>Q(1,2):
            z=(z-1)/(1+z)
            base=Q(PI,4*S)
        a=sum((-1)**j*z**(2*j+1)/(2*j+1) for j in range(24))
        require(abs(z)**49*S<1)
        tab.append(int((a+base)*S))
    return tab

TAB=angle_table()
require(S < 9*32**9)


def atan_scaled(t):
    # t/S belongs to [0,1]. Subtract arctan(k/32) before Taylor.
    k=32*t//S
    r=(32*t-k*S)*S//(32*S+k*t)
    z=r*r//S
    return TAB[k]+r-r*z//(3*S)+r*z*z//(5*S**2)-r*z**3//(7*S**3)


@lru_cache(maxsize=98304)
def parts(n,m):
    # Clipped arccos(n/sqrt(m)) and its circular segment factor.
    if n*n>=m:
        v=PI if n<0 else 0
        return v,v
    if n==0:
        return PI//2,PI//2
    k=m-n*n
    if k<=n*n:
        a=atan_scaled(isqrt(k*S*S)//abs(n))
    else:
        a=PI//2-atan_scaled(isqrt(n*n*S*S//k))
    if n<0:
        a=PI-a
    return a,a-n*isqrt(k*S*S)//m


def evaluate(x,y,r,solid):
    # Return 2*pi*S times either sphere fraction or unnormalized solid.
    if x<=-r or y<=-r:
        return 0
    if x>=r or y>=r:
        u=min(x,y,r)
        if not solid:
            return PI*(r+u)//r
        return PI*(2*r**3+3*u*r*r-u**3)//(2*C**3)
    H=r*r-x*x
    K=r*r-y*y
    a,b=parts(-x-3*y,8*H)
    c,d=parts(-y-3*x,8*K)
    g=parts(-r*r-3*x*y,9*H*K)[0]
    surf=PI-g+(x*a+y*c)//r
    if not solid:
        return surf
    return (2*r**3*surf+x*H*b+y*K*d)//(2*C**3)


def derivative(x0,x1,y0,y1,r,solid):
    # Range for the partial in x, with the 2*pi multiplier included.
    if x0>=r or x1<=-r:
        return 0,0
    x0=max(-r,x0)
    x1=min(r,x1)
    H0=r*r-max(x0*x0,x1*x1)
    H1=r*r-(0 if x0<=0<=x1 else min(x0*x0,x1*x1))
    lo=-x1-3*y1
    hi=-x0-3*y0
    a,b=parts(hi,8*(H0 if hi>=0 else H1))
    c,d=parts(lo,8*(H0 if lo<0 else H1))
    if solid:
        return max(0,b-100)*3*H0//(2*C*C),(d+100)*3*H1//(2*C*C)+1
    return (max(0,a-100)*C//r if H0 else 0),(c+100)*C//r+1


def prove(h,L,atoms,limits):
    # Check the full rank strip in the two plane thresholds.
    H=h*C//1000
    l=L*C//1000
    atoms=[(r*C//10000,p) for r,p in atoms]
    last=0
    count=0
    for t,bnd in limits:
        stack=[(-t*C//1000,-last*C//1000,-t*C//1000,H)]
        last=t
        while stack:
            x0,x1,y0,y1=stack.pop()
            y0=max(y0,x0)
            x1=min(x1,y1)
            if x0>x1 or y0>y1:
                continue
            y2=0 if y0<=0<=y1 else min(y0*y0,y1*y1)
            if 9*(x1*x1+y2)+6*min(x0*y1,x1*y1)>8*H*H:
                continue
            x=(x0+x1)//2
            y=(y0+y1)//2
            val=evaluate(x,y,C,True)-evaluate(x,y,l,True)
            for r,p in atoms:
                val-=p*evaluate(x,y,r,False)//10000
            val+=1000
            count+=1
            for i,j,k,m,z in ((x0,x1,y0,y1,x),(y0,y1,x0,x1,y)):
                a,b=derivative(i,j,k,m,C,True)
                c,d=derivative(i,j,k,m,l,True)
                a-=d
                b-=c
                for r,p in atoms:
                    c,d=derivative(i,j,k,m,r,False)
                    a-=p*d//10000+1
                    b-=p*c//10000
                val+=max(a*(i-z),b*(j-z),0)//C+1
            if val*10**6<=2*(PI-1)*bnd:
                continue
            if max(x1-x0,y1-y0)<4:
                print('unresolved',h,t,bnd,x/C,y/C,val/(2*PI))
                require(False)
            if x1-x0>=y1-y0:
                stack.extend([(x0,x,y0,y1),(x,x1,y0,y1)])
            else:
                stack.extend([(x0,x1,y0,y),(x0,x1,y,y1)])
    print(h,'boxes',count,flush=True)


def local_bounds():
    three()
    require(abs(PI-P*S)<1 and abs(PI-U*S)<1)
    require(A < B < Q(".195914"))
    d = [Q(".804"), Q(".304"), Q(".08")]
    require(1-B >= d[0] and Q(1, 2)-B >= d[1])
    data = [(810,660,[(7750,2510),(8000,4200)],
             [(165,8850),(228,9100),(356,10700)],Q(".0036")),
            (560,450,[(7012,8400)],
             [(73,13580),(101,13600),(158,13730),(442,14075)],Q(".00031"))]
    for h,l,atoms,limits,eps in data:
        t = [Q(s,1000) for s,b in limits]
        H = Q(h,1000)
        require(0 < t[0] and t == sorted(t) and t[-1] < H <= 1)
        require(len(d)==len(t) and all(u**3*x>=eps for u,x in zip(t,d)))
        # The far case preserves all required pieces after cap replacement.
        for j in range(len(t)):
            score=A/3+(1-(t[j]/H)**3)/6
            score+=sum(max(0,min(Q(".0648"),edge_score(u/H)))
                       for i,u in enumerate(t) if i!=j)
            require(score>Q(1,3)+2*eps/(3*H**3))
        # Near case. Check the shell bound for every rank.
        require(0<l<1000 and all(l*10<=r<=10000 and p>0 for r,p in atoms))
        require(len(atoms)<=2 and C%10000==0 and all(b>0 for t,b in limits))
        require(all(u[1]<=v[1] for u,v in zip(limits,limits[1:])))
        prove(h,l,atoms,limits)
        coeff=1-Q(l,1000)**3-sum(Q(p,10000) for r,p in atoms)
        require(coeff>0 and (1-B)*coeff-sum(Q(b,10**6) for s,b in limits)>eps)
        d.append(eps)
    return d


def edge_score(t):
    # Lower bound for F-2V/3 at nearest-edge distance t or less.
    require(0 < t < 1)
    scale = 10**12
    z = Q(isqrt(int((1-t*t)*scale*scale)), scale)
    return A/3-Q(".05002")*(1-z**3)-Q(".0321")*t**3+Q(".01249")*t**4


def third_face(scale, t, small):
    """If the third plane cuts, use the common vertex and a cap test."""
    # The bound L is less than 2/(3*scale^2).
    L = Q("1.441")
    require(3*scale**2*L < 2 and L > 1)

    def clearance(lo, hi, b):
        # b,c in [0,1], b+c <= 1+B, maximum at a vertex.
        require(0 <= lo < hi <= 1 and 0 < b < 1)
        for a in (lo, hi):
            require(a*a + b*b + 1 - a*(b+1) + b < L)

    # Low a: first face is a pure cap on radius s.
    prev = Q(0)
    for h, r in [(100, 330), (190, 400), (270, 460),
                 (330, 510), (360, 540)]:
        hi, s = Q(h, 1000), Q(r, 1000)
        clearance(prev, hi, s)
        require(hi < s < t[-1] and 9*(scale*s)**2 < 2)
        slots = [u for u in t if u < s]
        require(len(slots) in (3, 4))
        score = A/3 + (1-(hi/s)**3)/6
        score += sum(max(0, min(Q(".0648"), edge_score(u/s)))
                     for u in slots[1:])
        require(score > Q(1, 3)+2*small/(3*s**3))
        prev = hi

    # Since a>.36, the third plane cannot cut the t[-1] ball.
    for a in (prev, t[-1]):
        for b in (Q(0), t[-1]):
            for c in (Q(0), t[-1]):
                require(a*a+b*b+c*c-a*(b+c)+b*c < L)

    # High a: cover at most fraction f of either discarded cap.
    rows = [(400, 559, 455), (500, 578, 426), (600, 617, 375),
            (700, 648, 333), (800, 670, 270), (880, 679, 200),
            (940, 672, 120), (1000, 664, 0)]
    for h, m, num in rows:
        lo = prev
        hi, b, f = Q(h, 1000), Q(m, 1000), Q(num, 1000)
        clearance(lo, hi, b)
        require(lo > Q(1, 3))
        if lo*b >= Q(1, 3):
            cos_sq = (3*lo-b)**2/(8*(1-b*b))
        else:
            cos_sq = (9*lo*lo-1)/8
        z = P*f
        require(0 <= f < Q(1, 2))
        upper_cos = sum((-1)**i*z**(2*i)/factorial(2*i) for i in range(7))
        require(upper_cos > 0 and cos_sq >= upper_cos**2)
        lower = (1-hi**3)/6 - f*(1-b)/2
        require(lower >= 0 and hi > lo)
        if lo <= t[-1]:
            # Upper rounding of E(lo) via square root.
            z = 1-lo*lo
            g = Q(1+isqrt(int(z*10**24)), 10**12)
            E = B/3-Q(".05002")*(1-g**3)-Q(".0321")*lo**3+Q(".01249")*lo**4
            require(lower >= E)
        prev = hi
    require(prev == 1)
    print("Three-plane cases checked:", 5+len(rows))


def local_score(scale):
    d = local_bounds()
    print("Local void fractions, rounded down in units of 1e-9:",
          [int(x*10**9) for x in d])
    display = (80400000, 30400000, 8000000, 360000, 31000)
    require(all(x >= Q(v, 10**8) for x, v in zip(d, display)))
    require((Q(".05002")*9*P)**2 > 2)
    require((Q(".0321")*18)**2*3 > 1)
    require((Q(".01249")*36*U)**2 < 2)
    require(4*Q(".01249") < 3*Q(".0321"))
    k = Q(".226")
    require(2*(P*k)**2 > 1)
    require(1-Q(9, 8)*(k*k+(k/3)**2) > Q(".96")**2)
    require(U*k/3 < Q(8, 3)*Q(".96"))
    require(A/3-k**3/24 > Q(".0648"))
    t = [Q(x, 10000) for x in (548, 758, 1182, 3323, 7524)]
    small = Q(".000132")
    large = Q(".0028")
    require(len(t) == len(d) == 5 and t == sorted(t))
    require(all(x*u**3 >= small for x, u in zip(d, t)))
    excess = (A-1)/3 + sum(min(Q(".0648"), edge_score(u)) for u in t)
    require(3*excess > 2*large)
    print("Six-piece score excess in billionths, rounded down:",
          int(excess*10**9))
    third_face(scale, t, small)
    return small, large, t[-1]


def chord_coefficient(r, m):
    # Sphere of radius H about the point where multiplicity is tested.
    H = min(4*r, Q("1.34")*(m-r))
    require(2*r < m < Q(1, 2) and H > r and 2*H+2*r < Q(".816"))
    require((Q(".5")-A)*Q("1.34") < Q(".408"))
    require(Q(".204")*H >= Q(".16")*r)
    require(Q(".16")*2*P > 1)
    x = r/H
    k = Q(".289")*x/A
    a = A-Q(".075")*(x*k)**2
    b = Q(".289")*x-Q(".15")*x*x*k
    require(0 < x < 1 and 0 < b < a)
    g = Q(isqrt(int(10**12*(a*a-b*b))), 10**6)
    require(g > 0 and g*g+b*b <= a*a)
    require(Q(".408")*r/H >= g/2)
    return g


def packing():
    angles()
    scale = Q(".68")
    small, large, t = local_score(scale)
    trim = Q(".126")
    require(Q(".816")**2 < Q(2, 3))
    vertex = Q(".0438")
    require((3*A-Q(1, 2))/2 > vertex)
    total, previous = 0, Q(0)
    for j in range(1, 320):
        r = Q(j, 5000)
        R = scale*r
        m = max(trim, Q("2.8")*r)
        require(R < Q(".816")*m and 4*R < Q(".816"))
        g = chord_coefficient(r, m)
        length = 6*(1-2*m)-8*r*(1-vertex)/g
        require(length > 0)
        total += length*(R**3-previous**3)
        previous = R

    R, rho = previous, t*previous
    mix = small/large
    require(0 < mix < 1)
    mult = 2*((1-mix)*rho/chord_coefficient(rho, trim)
              + mix*R/chord_coefficient(R, trim))
    require(Q("1.415")**2 > 2)
    beta = total*(4*P/3)*small*12/(Q("1.415")*mult)
    print("Packing deficit in units of 1e-12, rounded down:",
          int(10**12*beta/(1+beta)))
    ceiling = Q(499999, 500000)
    require(1/(1+beta) <= ceiling)
    print(json.dumps({"interval": ["4000/4671", str(ceiling)]}))


if __name__ == "__main__":
    packing()
