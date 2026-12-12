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


def prove(h,L,atoms,low,upper,bnd,delta,far=False):
    # Check an entire nearest-distance band by interval subdivision.
    H=h*C//1000
    l=L*C//1000
    atoms=[(r*C//10000,p) for r,p in atoms]
    mn=low*C//1000
    mx=upper*C//1000
    require(0<=mn<mx<=H<=C)
    require(C%10000==0 and 0<=l<C and len(atoms)<=6)
    require(all(0<r<=C and p>0 for r,p in atoms))
    require(sum(p for r,p in atoms)<=15000)
    count=0
    stack=[(-mx,0,-mx,H)]
    while stack:
        x0,x1,y0,y1=stack.pop()
        y0=max(y0,x0)
        x1=min(x1,y1)
        if x0>x1 or y0>y1:
            continue
        near_min=8*x1*x1+max(0,-x1-3*y1)**2
        near_max=8*x0*x0+max(0,-x0-3*y0)**2
        if near_min>8*mx*mx or near_max<8*mn*mn:
            continue
        y2=0 if y0<=0<=y1 else min(y0*y0,y1*y1)
        if not far and 9*(x1*x1+y2)+6*min(x0*y1,x1*y1)>8*H*H:
            continue
        x=(x0+x1)//2
        y=(y0+y1)//2
        val=evaluate(x,y,C,True)-evaluate(x,y,l,True)
        for r,p in atoms:
            val-=p*evaluate(x,y,r,False)//10000
        val+=1000
        count+=1
        if delta:
            # Charge the void in the concentric core only once.
            z=min(l,max(mn,isqrt(near_min//8)))
            val-=2*(PI-1)*delta*z**3//(10**6*C**3)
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
        if val*10**6<=2*(PI*bnd-abs(bnd)):
            continue
        if max(x1-x0,y1-y0)<4:
            print('unresolved',h,low,upper,bnd,x/C,y/C,val/(2*PI))
            require(False)
        if x1-x0>=y1-y0:
            stack.extend([(x0,x,y0,y1),(x,x1,y0,y1)])
        else:
            stack.extend([(x0,x1,y0,y),(x0,x1,y,y1)])
    return count


def local_bounds():
    three()
    require(abs(PI-P*S)<1 and abs(PI-U*S)<1)
    require(A < B < Q(".195914"))
    d = [804000, 304000, 80000]
    require(1-B >= Q(d[0],10**6) and Q(1,2)-B >= Q(d[1],10**6))
    # For four pieces the first band uses h=0.820 and the others h=0.848.
    cases=[
        (848,[206,285,444],7000,[243,337,524],[-54900,-54900,-52200],[
            (270,450,[(4500,9),(5000,579),(5500,41),(7500,7881),(8000,169)],
             [8561,8623,8464]),
            (340,450,[(4500,13),(5000,608),(5500,196),(6000,289),(7500,3200),(8000,4496)],
             [5823,5858,4278]),
            (444,475,[(5000,305),(5500,485),(6000,308),(6500,98),(7500,1235),(8000,6252)],
             [5194,5214,2074])]),
        (680,[108,149,233,523],1000,[159,220,343,770],
         [-75000,-75000,-73000,-23000],[
            (380,350,[(6500,6312),(6750,2343)],[18085,18144,18234,18154]),
            (423,400,[(4000,9),(4250,103),(4500,90),(7000,8502)],
             [12939,12992,13084,12709]),
            (450,450,[(4750,135),(5000,84),(7250,8357)],[10100,10137,10229,9755]),
            (470,475,[(5000,170),(5250,110),(7250,2982),(7500,5226)],
             [8673,8707,8795,8221]),
            (490,500,[(5250,192),(5500,128),(7500,6662),(7750,1384)],
             [7564,7590,7675,7047]),
            (510,525,[(5500,280),(5750,120),(6000,201),(7750,5955),(8000,1711)],
             [5658,5658,5718,4955]),
            (523,525,[(5500,260),(5750,128),(6000,132),(7750,7720)],
             [6193,6217,6293,5434])])]
    for h,ranks,eps,u,bounds,tests in cases:
        H=Q(h,1000)
        t=[Q(x,1000) for x in ranks]
        require(len(t)==len(d)==len(u)==len(bounds))
        require(t==sorted(t) and 0<t[0] and t[-1]<H<=1)
        require(all(x**3*y>=eps for x,y in zip(t,d)))
        require(all(x<=H*Q(y,1000) for x,y in zip(t,u)))
        count=0
        if len(d)==3:
            # Shell plus a core contribution for the last piece.
            p=Q(5,4)
            L=Q(2,5)
            K=1-L**3-p
            require(K<0 and p/2-Q(3,4)*(1-L**2)<0)
            for j,w in enumerate(u):
                pay=d[-1] if j==2 else 0
                count+=prove(1000,400,[(10000,12500)],0,w,bounds[j],pay,True)
                cap=K/2
                if Q(w,1000)>L:
                    a=Q(w,1000)
                    top=(2-3*a+a**3)/4-p*(1-a)/2-Q(pay,10**6)*L**3
                    require(top<=cap)
                other=Q(sum(bounds)-bounds[j],10**6)
                require(H**3*((1-A)*K-cap-other)>Q(eps,10**6))
            # When the furthest piece is close, all ranks are <=0.337
            # after rescaling by 0.820. Omit any core credit.
            require(tests[0][0]==270 and Q(270,820)<=Q(u[1],1000)<L)
            require(Q(".82")**3*((1-A)*K-K/2-2*Q(bounds[1],10**6))>Q(eps,10**6))
        else:
            p=Q(142,100)
            for j,w in enumerate(u):
                count+=prove(1000,0,[(10000,14200)],0,w,bounds[j],0,True)
                s=Q(w,1000)
                cap=max((1-p)/2,(2-3*s+s**3)/4-p*(1-s)/2)
                other=Q(sum(bounds)-bounds[j],10**6)
                require(H**3*((1-A)*(1-p)-cap-other)>Q(eps,10**6))
        print(len(d)+1,'pieces, far boxes',count,flush=True)
        lo=0
        for hi,l,atoms,values in tests:
            require(len(values)==len(t) and lo<hi<=ranks[-1])
            count=0
            cutoff=820 if lo==0 and len(t)==3 else h
            for u0,b in zip(ranks[:-1],values[:-1]):
                count+=prove(cutoff,l,atoms,0,min(hi,u0),b,0)
            count+=prove(cutoff,l,atoms,lo,hi,values[-1],d[-1])
            K=1-Q(l,1000)**3-sum(Q(p,10000) for r,p in atoms)
            require(K>0 and 10**6*(1-B)*K-sum(values)>eps)
            print(len(d)+1,'pieces, band',lo,hi,'boxes',count,flush=True)
            lo=hi
        require(lo==ranks[-1])
        d.append(eps)
    return [Q(x,10**6) for x in d]


def edge_score(t):
    # Lower bound for F-2V/3 at nearest-edge distance t or less.
    require(0 < t < 1)
    scale = 10**12
    z = Q(isqrt(int((1-t*t)*scale*scale)), scale)
    return A/3-Q(".05002")*(1-z**3)-Q(".0321")*t**3+Q(".01249")*t**4


def third_face(scale, t, small):
    """Exclude only a ball with center moved inward along the altitude."""
    d=Q(".44")
    k=1/scale
    outer=t[-1]
    require(2*outer**2>1 and outer+d<k)
    # The edge foot is on the forward ray and b < a/3.
    # Put w=a-b. The upper bound at c=1 is convex in w.
    require(3*Q(".82")**2>4*outer**2)
    for w in [Q(0),Q(".82")]:
        require(outer**2+Q(3,2)*(1-w/2)**2-2*d*(1-w)+d*d<k*k)

    # Later pieces. For an edge foot at distance between outer and
    # sqrt(3)/2 with the vertex outside, the axial offset exceeds 1/2.
    # Verify that every such pose would violate shifted clearance.
    require(4*(1-outer**2)<Q(9,4))
    require(Q(".867")**2>Q(3,4))
    require(1+d-Q(".816")*d+d**2<k*k)
    for distance in [outer,Q(".867")]:
        for w in [2*distance/3,Q(1)]:
            require(distance**2+Q(3,2)*(1-w/2)**2-2*d*(1-w)+d*d<k*k)
    # For larger distances use the one-endpoint projected chord bound.
    require(6*(1-Q(3,4))==Q(3,2))

    def sep(a,b,c):
        # Squared distance to shifted vertex, in units of R.
        return Q(3,2)*(a*a+b*b+c*c-a*(b+c)+b*c)-2*d*(-a+b+c)+d*d

    # If b>=a/3, then c cannot be below the largest inner radius.
    for a in [Q(0),outer]:
        for b in [a/3,outer]:
            for c in [a/3,outer]:
                require(sep(a,b,c)<k*k)

    def clearance(lo,hi,B0):
        require(0<=lo<hi<=1 and hi/3<B0<1)
        for a in (lo,hi):
            # Maximize a convex quadratic on a clipped square.
            for b,c in [(a/3,a/3),(a/3,1),(B0,1)]:
                require(sep(a,b,c)<k*k)

    prev=Q(0)
    shallow=[(150,415),(290,500),(360,560)]
    for h,r in shallow:
        hi,s=Q(h,1000),Q(r,1000)
        clearance(prev,hi,s)
        require(hi<s<outer)
        slots=[u for u in t if u<s]
        require(len(slots)==4)
        score=A/3+(1-(hi/s)**3)/6
        score+=sum(max(0,min(Q(".0648"),edge_score(u/s))) for u in slots[1:])
        require(score>Q(1,3)+2*small/(3*s**3))
        prev=hi

    rows=[(400,560,455),(450,545,426),(500,525,398),(550,510,372),
          (600,500,348),(650,490,324),(680,460,300),(700,440,285),
          (710,430,275)]
    for h,m,num in rows:
        lo=prev
        hi,b,f=Q(h,1000),Q(m,1000),Q(num,1000)
        clearance(lo,hi,b)
        require(lo>Q(1,3))
        if lo*b>=Q(1,3):
            cos_sq=(3*lo-b)**2/(8*(1-b*b))
        else:
            cos_sq=(9*lo*lo-1)/8
        z=P*f
        require(0<=f<Q(1,2))
        upper_cos=sum((-1)**i*z**(2*i)/factorial(2*i) for i in range(7))
        require(upper_cos>0 and cos_sq>=upper_cos**2)
        lower=(1-hi**3)/6-f*(1-b)/2
        z=1-lo*lo
        g=Q(1+isqrt(int(z*10**24)),10**12)
        E=B/3-Q(".05002")*(1-g**3)-Q(".0321")*lo**3+Q(".01249")*lo**4
        require(lower>=E>0)
        prev=hi
    require(prev>=outer)
    print("Shifted three-plane rows checked:",len(shallow)+len(rows))


def local_score(scale):
    d = local_bounds()
    print("Local void fractions, rounded down in units of 1e-9:",
          [int(x*10**9) for x in d])
    display = (80400000, 30400000, 8000000, 700000, 100000)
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
    t = [Q(x, 10000) for x in (762, 1054, 1644, 3702, 7081)]
    small = Q(".000355")
    large = Q(".004")
    require(len(t) == len(d) == 5 and t == sorted(t))
    require(all(x*u**3 >= small for x, u in zip(d, t)))
    excess = (A-1)/3 + sum(min(Q(".0648"), edge_score(u)) for u in t)
    require(3*excess > 2*large)
    print("Six-piece score excess in billionths, rounded down:",
          int(excess*10**9))
    third_face(scale, t, small)
    return small, large, t[-1]


def chord(mt, t):
    require(mt>2 and t>1)
    X=1/t
    k=Q(".289")*X/A
    a=A-Q(".075")*(X*k)**2
    c=Q(".289")*X-Q(".15")*X*X*k
    require(a>c>0)
    g=Q(isqrt(int(10**12*(a*a-c*c))),10**6)
    require(g>0 and a*a>=g*g+c*c)
    require(Q(".708")**2>Q(1,2))
    slope=Q(".408")*X-g/2
    require(slope>0)
    for j in range(100):
        z0,z1=Q(j,100),Q(j+1,100)
        # Axial coordinate is at least r*(b0+v), v=u+b.
        b0=mt-1+z0*z0/2
        base=A-Q(1,2)+Q(".408")*b0*X-Q(".16")*(z1*X)**2
        if base>=0:
            continue
        stop=min(2,-base/slope)
        for v in [0,stop]:
            cut=Q(".708")-(b0+v)/(t+z1)
            require(-1<=cut<=1)
            area=A*(1-cut)*(1-z1*X)**2/2
            require(area>=g*v/2)
    print("Sphere chord coefficient in millionths",int(g*10**6))
    return g


def packing():
    angles()
    scale=Q(".864")
    small,large,t=local_score(scale)
    trim=Q(".124")
    require(Q(".816")**2<Q(2,3))
    require(Q(".16")*2*P>1)
    # Sphere coverage from the body of the shifted vertex itself.
    m0,H=Q("2.45"),Q("2.57")
    g=chord(m0,H)
    shift=Q(".44")*scale
    vertex=Q(".054")
    require(shift/H < Q(".15") and Q(".15")/3 < Q(".06"))
    require((3*A-Q(1,2))/2*(1+Q(".756")*shift/H)**2>vertex)
    require(1+shift<m0 and 0<shift<1)
    total,previous=0,Q(0)
    for j in range(1,341):
        r=Q(j,5000)
        R=scale*r
        m=max(trim,m0*r)
        require(m<Q(1,2) and 2*(H+1)*r<Q(".816"))
        require(R<Q(".816")*m and 4*R<Q(".816"))
        length=6*(1-2*m)-8*r*(1-vertex)/g
        require(length>0)
        total+=length*(R**3-previous**3)
        previous=R
    R,rho=previous,t*previous
    mix=small/large
    require(0<mix<1)
    def mult_one(a,M,T):
        require(M*a<=trim and 2*a*(T+1)<Q(".816"))
        return 2*a/chord(M,T)
    mult=(1-mix)*mult_one(rho,Q("2.98"),Q("3.15"))+mix*mult_one(R,Q("2.11"),Q("2.13"))
    require(Q("1.415")**2>2)
    beta=total*(4*P/3)*small*12/(Q("1.415")*mult)
    print("Packing deficit in units of 1e-12, rounded down:",
          int(10**12*beta/(1+beta)))
    ceiling=Q(99999,100000)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
