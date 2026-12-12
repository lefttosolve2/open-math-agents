"""Exact decision-tree verifier for a family of rooted blocker trees."""

from functools import lru_cache, cache
from math import acos, cos, isqrt
import base64, zlib
from fractions import Fraction

S = 2**24
P = 4096


@cache
def point(i):
    # Half-angle parametrization of the upper semicircle.
    a = i if i <= P else 2 * P - i
    return ((P * P - a * a) * (1 if i <= P else -1), 2 * P * a, P * P + a * a)


@cache
def cheb(k):
    # T and derivative as tuples of polynomial coefficients.
    f, g = [1], [0, 1]
    for i in range(1, k):
        f, g = (
            g,
            [-f[0]]
            + [
                2 * g[j - 1] - (f[j] if j < len(f) else 0) for j in range(1, len(g) + 1)
            ],
        )
    return g, [j * y for j, y in enumerate(g) if j > 0]


@cache
def line(k, j):
    if k == 1:
        return (0, S)
    w = Fraction(j, 1024)
    f, g = cheb(k)
    # cos(pi/k) < w <= 1, checked using the signs of derivative polynomials.
    if not (
        2 <= k <= 10
        and w <= 1
        and all(
            sum(v * w**i for i, v in enumerate(cheb(h)[1])) > 0 for h in range(2, k + 1)
        )
    ):
        raise ArithmeticError("invalid tangency")
    a = sum(v * w**i for i, v in enumerate(f))
    b = sum(v * w**i for i, v in enumerate(g))
    y = k * w ** (k - 1) / b
    x = w**k - a * y
    return int(x * S) + 2, int(y * S)


def tangent(k, f, r):
    if k == 1:
        return 0, S
    f = min(r, max(-r, f))
    w = cos(acos(f / r) / k)
    return line(
        k,
        max(
            (0, 0, 1, 513, 725, 829, 887, 923, 947, 963, 974)[k],
            min(1024, int(w * 1024 + 0.5)),
        ),
    )


def low(L, z, x):
    (a, b, c), (d, e, f) = L
    if L[0] != L[1] and z * b >= x * a and z * e <= x * d:
        return -isqrt(z * z + x * x) - 1
    return min((z * a + x * b) // c, (z * d + x * e) // f)


def high(L, z, x):
    return -low(L, -z, -x)


class Arm:
    def __init__(self, angles, q, n, mult=1, extra=0):
        self.mult = mult
        self.extra = extra
        self.t, self.d = angles
        self.q = q
        self.n = n
        self.delta = (point(0), self.d[1])
        self.co = high(self.t, S, 0) + high(self.d, S, 0)
        self.cm = low(self.d, S, 0)
        self.dm = high(self.d, S, 0)

    @lru_cache(maxsize=130000)
    def bounds(self, z, x, y, r, full=False):
        a = low(self.q, x, y)
        b = high(self.q, x, y)
        f = max(-r, low(self.t, z, a))
        g = min(r, high(self.t, z, b))
        low1 = (z + low(self.delta, f, -isqrt(r * r - f * f) - 1)) // 2
        low2 = 0
        if f > 0:
            lo = min(
                (c * S // u + self.cm) * ((c * z + s * a) // u) for c, s, u in self.t
            )
            low2 = max(0, lo // (2 * S))
        if not full:
            return low1, low2
        hi1 = (z + high(self.delta, g, isqrt(r * r - g * g) + 1) + 1) // 2

        def top(k):
            if k == 1 and g <= 0:
                return 0
            A, B = tangent(k, (f + g) // 2, r)
            # S r T_k((v.b)/r) <= A r + B (v.b).
            # AM-GM, with a freely chosen multiplier beta > 0.
            v = max(0, A * r + B * g)
            u = self.co * v // (2 * S * S) + 1
            beta = max(1, v * S // max(1, self.co))
            l = max(
                0, high(self.t, z * B + beta, b * B) + beta * self.dm // S + 1 + A * r
            )
            return min(u, l * l // (8 * beta * S) + 1)

        U = top(self.n - 1)
        V = top(self.n - 2) if self.n >= 3 else -r
        if self.mult == 0:
            W = top(self.n - 3) if self.n > 3 else -r
        elif self.mult == 1:
            W = V
        elif self.mult == 2:
            W = V
            V = U
        else:
            V = W = U
        return low1, low2, hi1, U, V, W


@cache
def free_suffix(n, z, r):
    if n < 1:
        return -r
    A, B = tangent(n + 1, z, r)
    return (A * r + B * z) // S + 1


def test_support(A, B, kind):
    for x, y in kind:
        z = -S
        x *= S // 8
        y *= S // 8
        r = isqrt(z * z + x * x + y * y) + 1
        F = A.bounds(z, x, y, r, True)
        G = B.bounds(z, -x, y, r, True)
        h = sorted(F[2:] + G[2:] + (free_suffix(A.extra, z, r),) * 3)[-8:]
        l = max(S, -F[2], -G[2])
        if 6 * (h[7] + h[6]) + 3 * h[5] < 5 * l:
            return True
    return False


@cache
def rays(n, tilt, d):
    # positive and negative coordinate heights h=±H.
    out = []
    for i in range(-n, n + 1):
        H = (n - abs(i)) * S
        x = S * i
        z = H - tilt * i * (S // 16)
        y = z * d // 16
        out.append((z, x, y, isqrt(x * x + y * y + z * z) + 1, H))
    return tuple(out)


def value(u, v, a, b):
    C = u * b
    D = v * a
    den = a * b
    return (C * C + C * D + D * D) * S**4 // (den**3)


def improve(H, E, n):
    ii = [i for i in range(2 * n + 1) if E[i] < H[i]]
    if len(ii) <= 1:
        return 0
    start = max(0, ii[0] - 1)
    end = min(2 * n, ii[-1] + 1)
    best = None

    def cross(i, j):
        return (n - abs(i - n)) * (j - n) - (i - n) * (n - abs(j - n))

    for i in range(ii[0], ii[-1] + 1):
        # Only constraints at potentially improved directions matter.
        Y = H.copy()
        for j in ii:
            if i == j:
                continue
            k = i + 1 if j > i else i - 1
            sgn = 1 if j > i else -1
            b = (sgn * (H[i] * cross(j, k) + H[k] * cross(i, j)) + n - 1) // n
            Y[j] = max(E[j], min(Y[j], b))
        t = 0
        for j in range(start, end):
            if H[j] == Y[j] and H[j + 1] == Y[j + 1]:
                continue
            u, v = (n - abs(j - n)) * S, (n - abs(j + 1 - n)) * S
            val = value(u, v, Y[j], Y[j + 1]) - value(u, v, H[j], H[j + 1]) - 1
            t += max(0, val)
        if best is None or t < best:
            best = t
    return best


def test(A, B, d, n=12, tilt=0):
    H = []
    F = []
    G = []
    prev = None
    p = 0
    for z, x, y, r, h in rays(n, tilt, d):
        P = A.bounds(-z, -x, -y, r, True)
        Q = B.bounds(-z, x, -y, r, True)
        L = (
            (z,)
            + A.bounds(z, x, y, r)
            + B.bounds(z, -x, y, r)
            + (-z // 3, P[0] // 3, P[1] // 3, Q[0] // 3, Q[1] // 3)
        )
        if prev:
            v = min(
                (value(u, h, a, b) + 1 for a, b in zip(prev, L) if min(a, b) > 0),
                default=None,
            )
            if v is None:
                return False
            p += v
        prev = L
        u = h
        R = max(1, -z, P[2], P[4], Q[2], Q[4], free_suffix(A.extra, -z, r))
        F.append(max(R, P[3]))
        G.append(max(R, Q[3]))
        H.append(max(F[-1], G[-1]))
    v = sum(
        value((n - abs(i - n)) * S, (n - abs(i - n + 1)) * S, H[i], H[i + 1])
        for i in range(2 * n)
    )
    if v > 8 * p:
        return True
    if v < 6 * p:
        return False
    return v + improve(H, F, n) + improve(H, G, n) > 8 * p


@lru_cache(maxsize=8192)
def arm(t, d, q, n, m, e):
    return Arm((t, d), q, n, m, e)


@cache
def double(i):
    c, s, r = point(i)
    return c * c - s * s, 2 * c * s, r * r


DIR = [
    (x, y)
    for x in (0, 2, -2, 4, -4, 8, -8, 16, -16, 32, -32)
    for y in (0, -2, -6, -16, -40)
]
SECT = [
    (0, 0, 0, 12),
    (1, 7, 1, 12),
    (-1, -7, 1, 12),
    (0, 0, 2, 12),
    (0, 0, 1, 12),
    (1, 4, 1, 12),
    (-1, -4, 1, 12),
    (0, 3, 0, 12),
    (0, -3, 0, 12),
    (0, 3, 1, 12),
    (0, -3, 1, 12),
    (0, 0, 3, 12),
    (1, 2, 1, 12),
    (-1, -2, 1, 12),
    (0, -1, 3, 12),
    (0, 1, 3, 12),
    (0, 0, 4, 20),
    (0, -2, 4, 20),
    (0, 2, 4, 20),
    (0, 0, 2, 20),
    (0, -2, 2, 20),
    (0, 2, 2, 20),
    (1, 9, 1, 20),
    (-1, -9, 1, 20),
]
BOX = ((0, 2 * P),) * 4 + ((0, P),)


def anglesum(a, b):
    c, s, r = point(a)
    d, t, p = point(b)
    return (c * d - s * t, s * d + c * t, r * p)


def overlap(b):
    (i, h), (j, k), (_, r), (_, s), (_, q) = b
    if r + s >= 2 * P:
        return True
    # cos(angle(b,b')) = cos(t)cos(u)−cos(2q)sin(t)sin(u)
    a1 = (point(i), point(h))
    a2 = (point(j), point(k))
    z = -low((double(q), double(q)), S, 0)
    sa = max(0, high(a2, 0, S)) if z >= 0 else low(a2, 0, S)
    y = (z * sa + S - 1) // S
    x = max(high(a1, high(a2, S, 0), y), high(a1, low(a2, S, 0), y))
    c, t, n = anglesum(r, s)
    return n * x >= S * c


class Third:
    def __init__(self, t, d, q, n, m, e):
        self.t = t
        self.radius = d
        self.q = q
        self.n = n
        self.extra = e
        self.mult = m

    @lru_cache(maxsize=80000)
    def bounds(self, z, x, y, r, full=False):
        a = low(self.q, x, y)
        b = high(self.q, x, y)
        f = max(-r, low(self.t, z, a))
        g = min(r, high(self.t, z, b))
        lo = max(0, f * self.radius[0] // S)
        if not full:
            return 0, lo

        def top(k):
            if k == 1 and g <= 0:
                return 0
            A, B = tangent(k, (f + g) // 2, r)
            return self.radius[1] * max(0, A * r + B * g) // (S * S) + 1

        U = top(self.n - 2)
        V = top(self.n - 3)
        W = top(self.n - 4) if self.n > 4 else -r
        if self.mult > 0:
            W = V
        if self.mult > 1:
            V = U
        if self.mult > 2:
            W = U
        return 0, lo, 0, U, V, W


@lru_cache(maxsize=8192)
def third(t, d, q, n, m, e):
    return Third(t, d, q, n, m, e)


def align(b):
    (i, h), (j, k), (_, r), (_, s), (_, q) = b
    a1 = (point(i), point(h))
    a2 = (point(j), point(k))
    z = -low((double(q), double(q)), S, 0)
    sa = max(0, high(a2, 0, S)) if z >= 0 else low(a2, 0, S)
    y = (z * sa + S - 1) // S
    return max(high(a1, high(a2, S, 0), y), high(a1, low(a2, S, 0), y))


def limit(b):
    (i, h), (j, k), (r, R), (s, _), _ = b
    rad2 = (high((point(j),) * 2, S, 0) + high((point(s),) * 2, S, 0) + 1) // 2
    return min(
        S * R // (2 * P),
        rad2 * align(b) // S + 1,
        free_suffix(2, high((point(i),) * 2, S, 0), S),
    )


def skip(m, b):
    n, o, p, r, e, shared = m
    if shared == 2:
        return b[1][0] + b[3][0] >= 2 * P or limit(b) < S * b[2][0] // (2 * P)
    return (
        (n == o and p == r and b[0][0] > b[1][1])
        or (shared and not overlap(b))
        or b[0][0] + b[2][0] >= 2 * P
        or b[1][0] + b[3][0] >= 2 * P
    )


def check(m, b, idx):
    m, j, first, second, e, shared = m
    t, u, r, s, q = [(point(i), point(k)) for i, k in b]
    i, k = b[-1]
    first_arm = third if shared == 2 else arm
    if shared == 2:
        r = (S * b[2][0] // (2 * P), limit(b))
    if 0 <= idx < len(DIR):
        return test_support(
            first_arm(t, r, q, m, first, e), arm(u, s, q, j, second, e), [DIR[idx]]
        )
    ref, tilt, which, n = SECT[idx - len(DIR)]
    d = (8 * (i + k) + P // 2) // P
    dd = [d, 0, d + d // 2, 2, d + 1][which]
    if ref:
        if dd:
            raise ArithmeticError("oblique probe mismatch")
        zero = (point(0), point(0))
        opp = (double(i), double(k))
        A = first_arm(t, r, zero if ref > 0 else opp, m, first, e)
        B = arm(u, s, opp if ref > 0 else zero, j, second, e)
    else:
        A = first_arm(t, r, q, m, first, e)
        B = arm(u, s, q, j, second, e)
    return test(A, B, dd, n=n, tilt=tilt)


def children(b, i):
    lo, hi = b[i]
    mid = (lo + hi) // 2
    if mid == lo:
        raise ValueError("empty split")
    return [b[:i] + ((x, y),) + b[i + 1 :] for x, y in ((lo, mid), (mid, hi))]


def replay(m, data):
    def cert(b):
        if skip(m, b):
            return
        code = next(data)
        if code < 5:
            for child in children(b, code):
                cert(child)
        elif not check(m, b, code - 5):
            raise ArithmeticError("failed geometric bound")

    cert(BOX)
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


# Limits are (left depth, right depth, left multiplicity, right multiplicity,
# residual depth, initial configuration). Configuration 2 uses depth 3 on the
# left under the depth-2 right vertex. In configuration 1, the two depth-2
# vertices must have the same parent. Configuration 0 allows either case.
ARM_DATA = {
    (5, 4, 3, 3, 2, 0): (
        b"c-q}p(T?0I424X{!_33vb^gV>DiG<C?f?Hz?PEhoHg|WntyHyA25d0K82jLH-udA&qPe>;qX{w+{6I9&g$QICF"
        b"0U!+bX}1%e=OBV7A6;CgaS{PVkJB*YWxu65HGLM$Ki#A+{6nZ%*}}j8`H_{7Tv1p(ky{L>pb>cWb1F2k(N=mpJ"
        b"eGPlYElll0fh|X~HI~<O(fUG$~Zwi(5=Jlb&@`2pDA=t{@UsBRM8m9e+B=yraCEfb}CKo{MgZY=rDDJAohFe{s"
        b"fOJT+=+u7^jt%eKARk@>hrU^t7<+2P!z=-KJwcPJoMNa5Ou?YMQZTxSNEF`V@zzMsmv!N^w*^`=}Dn)*gg_2wo"
        b"t+jZBQ#wE+OnjpxV?{ByU86VSPj!mfpPQ$7f<POGfY|b$>57MT}+-X;-;R1I_w2JpeVkf49>-(i(W1kwM%XjA="
        b"G>_TknI%SuV)8EQ?y|=`#MwGq_^5t=RMDJG^kud#?89Jz)r%j@7GdOOB+O$HVl(}rwm!i2c5KRBmtuAxgbsHTe"
        b"_$(fI=Qi8Xo{Z+jVC)+Pki8oC&j`S6^ayuMCPZQv$0RO=hqbMAW-wx!WgLHskp32u2aZhX=H#g8WQ|78EBH|2c"
        b"trq<(VZI^A^Q4Pj9**HHb&T*n80kEcH42Qt%!~P%g4!S^MXqt?gJzJZ=)Qk5M}MM1V0Nhd7m%=u|V?H@vE;zDG"
        b"KRq8+sB(FVq`<{2^JdvzF3LZYzBu@_QPzh__lkT=r>2nI0+$tauvfX8aTl3&-uaYaLJH&B^O@*Qo&h0!|&Vxlw"
        b"!u7kUxg$cZnk|ZJHGiH6^`ErKV?;n~`PWwg{6vYD``5tK{edIf9-t;gzBc^097u>xBj$a1~W_tiBO~WqRiP}ze"
        b"9}*<vK)|CdXLvzCusY5^K9{`d26QbXDugob0_V=N{ko-2^Xg?6!xq7%SOhN;!RzXA9y^A12ex-j!Oa#40t*3Ev"
        b"XUw(Xp9tLctZCV0|*Ad@6Ay7a$QxlXoO|0PiX1S!z$O}^a;bgm(tRx%(Hn`BBV?bCR3H1r@1|3p9AOBb#J@6G;"
        b"#Flv-1IbO&{Q2`W*eVjL=fy`DdfO2TuTfulkp8Jlr;vcBoGkOG!&bD;w#~pVO+6>p`jixIVmVfjEPW)BU_cK9)"
        b"%NPzaq?(4jB>KP<(<u@sZ?Z-d?nk7U8O6^T5Sot20C7hV$duu4FTZ=!HFZ|g_hLII*x)c)JuOYu_f{I$x}SwVv"
        b"sj493vh*5%_V;gLmzg|0_BK!C1hkC%jBZ)%ychy<c3El=b2QxfK^kcyE0gyv7lCfPUuT{xQ;4d`dWGD=mbT&No"
        b"`4G_T4aqx0PK1P4k?<vRo)iqdujB;@^}P+PFcPHZ7j&xs5H=I9T~!IB!hc{el85#;J5)8$!ll{t?yOhLp1H8%K"
        b"foMshAuyf{g0=cV?X!fxzjkHZnr~70d8s(F=jOHo^DNl^iF@XGj2ZsM+mF_"
    ),
    (5, 5, 0, 0, 0, 0): (
        b"c-nPY>yGQH4u&Lfq;^Z4_2c~6&qAxsMH-l7I@<65GROXG2<=*D)JeD)FuvO{*4Sm;<l(Ga)_<In#`ftQ{poCR^"
        b"rLnu1Xl>6l(kTg7luGToeK05uweRN35LJ}Z<AbF)<;U*+>8%?O&-k@5{)}P%w2FEomR>vxq%-YlQUk1P^6(q6W"
        b")8wX6ItZRnP%e6Lu!pAXxRyj6xX(<LM<3lKiyvzl4>K$~ISe@IYR9BZ4TlGzBaR15Jx)htIjgXT``@48czw8$y"
        b"~UZHOI-IEI!O>6VdxQ7*<rp$FghMh$(%^_(r?GBp#C$%86B(T`u=c~I07>6Bp6rx?BexDH9cqZ9+~;j*RKwzNh"
        b"(H<w~Awl#ndUuCY%Qi7LV7$$I2rrMb3aLw^gPNH3CYg%;S>5CB|kPgrRZ(7g>I3eqV1Fb3l8dLvk0q+5bA({oB"
        b"nC?cH^Jzn65E9}>H(W|tT2a1j3N!KXGw^NN#MlRktxYV{jfEF-OlNT)qE0`38GH34>YEqZr|{?p&?GP-7Vv(&-"
        b"GexkmXH!IkQUY!0SyVuc;8C6*cz!@y%%xevpgPvui$Xk-a$yxDOKZ3AR>o$A>^(&*I(T!0ZNr7ymeMt>CpUS#<"
        b"?K?6A(cNNb9zPH|j8NOWa^AF^Gx13y(4ne16)RSK(}9kj4V|#vjM8AkzP--8!U2Sne_&*b35sP1uUiFg>c1D-$"
        b"nMl3NfBotP#aW+ryccra&DTEQ1$N;L`USu63w$8#rdYZdKdIASUDD>1N-9=zopQcV+^AnOoo@N6p}U<jlUS3cW"
        b"a1-nyC)o$UnlfB~GX52P3D1(7EoP>i|s|?RFuKL2g{hVT>hX=Nnjo(#6y95;Qcmb)?UbItC%yn0+TCpy(;l|0*"
        b"r`N92u;i0jXS2NIyzpgno{)UQZVeqjZVe2#6Gz6UlCmh+K3_u+9eZ2FG4I^XruSt!&yL5?J;H%`aa-^sS+LG(u"
        b"HUI<rnYW2Bdf&2>+E7h4nq{8`i><gawOe*sGY~(s#Yel`+39%LCS(y+1+$VcCRVoagQpj@ZFDxKupew7g6UP<N"
        b"dBWf_=3?TksLxi)A(pxqGqf^rc>mTy(hf2tw@j<#qU<K5W!#30{-&VzJnT*4vQS-{o~zg{TZ)E4^v4@Q1;6*dr"
        b"FNRpgD>$z0DWaV&n@t3oJK&EN|+b_lo1EaWB!L2evpYv_h7V2*dm8sZ2qlM)*|;T2Jtbn+`Q2k__-6B!St6iDV"
        b"iFNk}bniwV`yMcg7`eE9@)UXNkSM?=KVlg@+ICywao_;SKney6G2PmG22l{@!<GoDv35r29I1yRBdu$-Kl3XW2"
        b"x{r1H?`-|LHCa2=SFsPGxB5~R(c>$OW>-0!#&S&(dhfa;{*>gB31+%z76eq{mLJh?fBWk@B8q`g)!oG${QQ{19"
        b"?Q^c8vP>5n`2RPahUxOvHLm*+|q*Itn6%F=E#-@X!pY$hkYA03Pw|O#)^YLonzkl5ZoqX2Sc;M0MV=NLdZSnAd"
        b"@D@G#W5>O6JMLa;F5=-S$;5^%X>ui)wV?7vGwi+q?byKW0&{E>1$@{hk**|20p()^nI%lb`fcy1;`y8DHiHQ<@"
        b"0<LhFNFz?o|RH3IwB{v5_Wch=13dom&?f(36A^U>U44uBJk_AcHAC%zzXyda?9&!^feY92UH*u`!D=4i`RIA^4"
        b"%6T+Xo6DC2&N0MZ~50Tbjg%wN~@TKAM$5HxqMRwLMc}7^!CwUb?x4BCaCsK79LuMRpP!Sc7K&>J|yPbJ@?mW&W"
        b";pWiMfMr92r>O%|-MowTLNd*>gG%mZj@%thL0HMxZbsz~_!;{yVIUFl@Q0XvkWQPQZ;Gmp??1;v`xH@isoPhjr"
        b"^?*%w(`7<Wjvet9yetc@!DPYfDQXOUM$3+0f5LOYyo3_9N%)J$d$g{y33>}BA`bXP?gA_OGdY2YlZmVM$ZtiVR"
        b"C@P@umCyIcOZ=yh>^{bx3L-tn46RiA=4+9+6|ZY9-CeeK7~9`JA@25co*90=9GCG~@zp*dP+wLkv?X7;L6B5r6"
        b"iR%x`mim)<4%HHlD;(7G6nY2;3!l~a5~9Cjt%mvqgLH?e{$b7D>d{M;9`&MAAjd3vq11qspEk4EI6TX-M>WOGC"
        b"T7rC@8%@Nz0?i@{+DCy;LM+rj0J&xjzc;_(_!~Klrk_2%Y0H!%a^wLr{FG=iy7%@sm!oQ(Nj~<_D0GSX#>fy3g"
        b"PleMmV50?G<S6nk(Wu^v#;cscx1#$z820Xm1J5JE6v4Q$pitW2beh7l`r$Nw9j0Mq$-QJiSz~D<fi6hQTG1FZU"
        b"DK30_u$YDFH}i+=cGZ*druqQe8%(nnmGKPHoRpBQ*<!$q*F&BSMvlg%vBO7xC=#=tnz}O^h{Pb<n0meK0J`bry"
        b"ASlAT-P)0?NZ)K3PMN9&J5A$`bpq0Xzb<b3{zDV->VFak{W?;`WZov*+2f2lKLwLD>#ULl<s+DNQ_&?TqC$EJr"
        b"v#dDAKvYNDrSR8w9CW(RqCKp@hFStrxa<uKVwie(^oKtmHy^*U~;b?%&rXwP*8TalqW@=_6~?T-oODI<RnpKat"
        b"M@XJ$k-MSHgq7Fq%BjFQcp~<BkHih-HCy|;!&UPeCHl(Trm`>sBkusg0$DjxTT|~)-*h$%A>-7;RsMNLqLOMxv"
        b"qQ8>MAc1+Dxy-}8r4Sma7x>@fWT=r4LOh)vF)}f+&QV1r{`M51^w>g7e>=m8W@a;))I@6K?mnd)#@^`1_tXsNE"
        b"xSM<F%&0EHIkkNX<0jTMPyY|rz>IVoJvUEFpZcQpzBj!YY#Q0ro-+SN^+(OsxP5+87p#Wa;5BMLy!D<zO*wmtY"
        b"I`>v>*rphX%lmA!t~oMx_N9BPEzRQDRiA*f2>QacNkLTJMRYRIbSzuz$ddOL@|zS9POa^_pLDOoH+zNgL*M-Ka"
        b"JQy_GLjE1YjA6)lBAxM>TiU^?BZj!sWfQA8oN(~`hk>+xI(rWaQRtW++0IYxaYjaMx|Tg`TPxCtya>t55{^!4#"
        b"tKfYWCHh1{sdwS3=xb<D^!7ps@{~8*0=U^cEzqFTtKEFs8@zue+W%K+E$x3<I+2W+*dKl$U)(9@hr;z^T3Kd&D"
        b"vIefh@_NrV26oQ#*Q`~_yR-v;+M)%+3}kg$<o?1<A}<WFKcq&u5j8)?cNV8F-aE3U;%K^!zka;jMtl-vAtTt;{"
        b"qhaLh*9r)ewL^`BIdb)7R}yZaA9j3o7%rec61Wwa-wu%!7d&Grxoyil76(|DW|V~9#_tFPp(W&E}7T2=5Vf{1{"
        b"R2zkz4T8j1Fesk@X^qUHVrhy7P^19Z0Oq$A{XtU$z$yef*F2zleTs^1$dIVyiId-F~|5=7;FqJ+1xtZK06Si34"
        b"%`#VOo`br*a;By61(ci>3mFQ;%5CuxkO^MCi~IO+"
    ),
    (6, 3, 0, 0, 0, 0): (
        b"c-qxh-Hxp)3<ec%;r8rj!AX!w)Xe+8&+gY2MV4zVXYV;VISCPH3zU!kX{@nbKgh@7>jO34^%0$Mp&{#l7*3Z&P"
        b"wk~(IU#3iU5wSxq^V*_*Gx%-kFpU<BQHw4C}wKf=``vTi}X^#xKTUzKwyzHu^QaD2f`IN$K~F_^Ky|;FF<;R#B"
        b"H$dZPaJ}RKp(x&h3U}Wqma6(_v*CV(cR>ALC$rG&IG~2N9iT5(`)pQwTd;Bv~*sKG!&l!k;9!Z8UJy6#s3*;*D"
        b"m@upLY+z_EO~UB0qTeK;7Iwp~3nVv3TipzJ$${XA@=6G*B9K{svzWIQ0!LWhrIKi9&7%hD|YH<UXpp<BcG!ujI"
        b"D#ZrKw+WWvxr4EpVP`o6ImsEBTFRX<YWPSrR5&?l%(6?b>Wx8XE$Mer}<uHbkJ8ENLoUBan9a~(-20PgS12gJo"
        b"?-%}@+t=RxZ71G6^sW0Hepjh{=<3`NypLmI6=5+kQ%ZUy+Y8t_Fv)gPqPE9VwV&Kf({&K%&~LE;?Gvaqw~txHX"
        b"yi>1dQe8TVNGVp%(Xh)vAKKxoX%sg0Li2P5q+d4gQSF{ogkM!@S!Ge%;2Q-{Ovq{%#$l#3%PG?R@njg)iw_bo-"
        b"au4g5+)sy4rj=1R!!$E>A(gWXsRU5y0fwe~JiLHm*!8@uJZ1n3KHHZe5Q)fdgeg$E95tK3jL<d_T|u25Sq;g1K"
        b"gx(5f*CA|S1+>LVL)$v_(ji@KGXiW4OdENbBjY>;e@f!e@qBdh2#Z?3XW4?6;0oY@#H38%*9H3L9XnKY8&C)<D"
        b"jG0cHGLusI~w}O?4|Cszs98|3dy0w-!0HRgSJl@BCeF>d0hziIFGJ%VbFL0gS-tQCascO%J40~2;odhrT%1y9*"
        b"cixFTvl!_l7BQuCCW_O-C2qUyRlvP+v}4noKINP_MPSYe+lEIqjxvIGoFu69ph}=e6|xmZTQx)vx~(KQ?K?ksU"
        b"+M*VpXI7DL0#mFOMZdQLc&Jb<f~*hqbxz?v50QSqKiX$LQLo>a*Ok#&p@@zsNGe$BSp?4T60DuSTu8aIf*aJi}"
        b"#GRmRhGwPleBQzO`k~9S{_6bX~qLN+bq>Z_ev%r6bN34c^w@C~%rU^&i#XFKQYsgS7g&SqMF?wcN3t7HDBSv;V"
        b"B}|DTml9M`Iot6X&CmJ)_JGt#f-#NjvHc=M{tkdx||%lU?n*)yH8AX<J{B$BhYM~H}-PtQxRxAh6_m*d~oC>*S"
        b"(RN{Dg7snHdxTF5~SHd}7x|D^fsPUkIHH{ItE;?WG(zp{TSyyEFyQ5m+EPdnyne!lx4WZuPB<I{&5qz#xIgtw*"
        b"@yP;E->F!nAC<f*SQnB7letT(13}07T`0{QHfiS4Bc<mzWz|2b^ONS~F`bDoaoo-4E;83JxHkFY2f4lH&%Rm0<"
        b"sPpOOLh(G@@4)8jPx9a-wdm(U;"
    ),
    (6, 4, 0, 0, 0, 1): (
        b"c-oa&+mhU>4#n8;YF>A~1$PB-9os$s|361s5*K&(B$Jef#zKJ5b>W!FOm<$haooCS+~oeZaO==GjIPD3Qz_CZE"
        b"0JPcOpIna;uIsj8YZl(S&zEZ<SyfUUCO&DFgeCRn}s8Vz(Yi$Ib~VHTK6fSti}abrQ40$nLAQvx-QW7ogOCc7Z"
        b"dIEoOfo#nj{QML^F4Yc|`1ORO*9A%uX*;yyy_u^Wc3lBzijgd{V~~!F$)pnR?GTXL`wbeq`)pa$0CPI*~okG%q"
        b">x>7Eg1&5_>@8|TQXA`UPyG24TVV`Dac3a8qD^+f+fdv=c8jj)5AFMfHtW)Pf(6$J&xRdh?DD3Ljc{Bhxhj`v$"
        b"%4|>EtvTz{71kw9RXTmF1@UA*bq2-GyrHG>Gm9<((m$B4g9^?*>n=%zXeoB@!6jPd#-BMjjIZJtYH7Qm5t1;<E"
        b"%vk8DE=OmMtjNgH>5e?YjJ&fgw!rjLd@>)KoVmHtF8$#}q+4j?WFaR^m@tEANf~eo+BE0X4ne!t1AjV*#uwQVK"
        b"hb4(i#jiX;*DxKczQe!`GoE#Mub)XcK|`Pl`DgtALNhlQ+7+Acr}cZZM{7+6Y^~eGbh?P`wuSZo0ss8kS-X{n}"
        b"5UVJqA)Ttf{oo<0@fOLfZ(bAZQ|x4yAx^2i#942^H*v^M3Df+YeaWKP)sCG((pc&;tjtWvHgR5kzrY*OPlAxSq"
        b"R_56!fTL$QsndEd#?sBNT~XcxEFh3tpqNqH0bg>&lOmZT0Q)RGVf;$p7lde)JHcb<03yI-^n^+fwv>>88TLWx_"
        b"=5bbaNqgCU<Qc@6p*)J>=FT>02(-W~Ov8mB&IgQ77D79t>H1zNflV}CITaqTqc*LyVn012th)?7$+SzrEsG-ml"
        b"mg%6><g6)^`cKZ70|UK!Die}QxkoX_1%k$qRqqO=AyHXAvgY2JgsDs%PFZKw6SXw%bpy}yrff13M9Eq7>amrmH"
        b"fKpntW<8FaXQald$5F!k1VModNib(4AoHUiC?8ANe>d>d|83GI8V@&%&TejiuqtE4=O<iEqIcyPfawu<PheUCJ"
        b"BnmRUL%&8aw&8RjbMgtl;X5fm*w&HZDb^&7+K^aEb?N<a83o(8F{F`Xw3HAr;liINGNc%7KZ=D_-1uIBB~~ATO"
        b"(jNrxgk)YcEBwnop6qk2CEx@&H9dtskK08$)Y9EXFZtHLflPnW;y(lxQzZD@E!T#yN)m{zC~Ezq0_!%iL9%JYg"
        b"oEPj)d^n*QUSVg6N9VdTLr?xpam0nH5>ey9WkKa7V?yJ}&(3x0|Ry@?gMKil<cRqGa)U7kHgWlXz%}}TNHtlru"
        b"P(M@$UaOq0d7l)%3Y2NiN)KaNV6$~Zw&Ct$tLmoO$-l1%x2S%>0C(CYQ3DIR5tuRJp+rh>3z%nO>yZu7^jyk6z"
        b"+*^<`YJ0F?t<M&1jj~`akOo%%Bd`0$fCm82MQ9bEf6qi{zwl3QxAHOhZs@;bPcv+5=U#rT?P|q8Z`>Rz{ImV3@"
        b"d*?lj`8?$ve3;!c1QXFFF=$et4%pW6<HKe1LLVL6nk7unY7ukc(;ZvTTb8%ct1*=P$@t(1UKx0F^N=Ze^MtV@-"
        b"0CUck6IMhq1;cmyYsJMJ!0r_lAzHN5cPGIwD}?l~xG#7zY(D@N?4h<Uv4B&l*<128|9RvrjZ@|dTxfVj;m-v=3"
        b"pQaJf0gzSn=`n3Ib+ir|#8P6txwjD|O9!DLr3j9^rD&6ncy?;%(MDghR29-64d0?PUa_0My1%30OdzJwmMCvV7"
        b"7RhVA{@yox-6(ZPznHDPeb7SBCZXye_)q5-#tPd9u<73je}?TNI{#-7-VpX*;d95$17Pk**$tUdu7{k!Xpf1uE"
        b"d`fYD|cDBJ;!4~KyiAcjCRVUQid^yO2&DjGVlUKJGFL5zqF4G5|)OS0OZ^fhrgk#Z`4#^kn)fzgcoUy*a9_aea"
        b"#Xq{FvnWVG4;rijh5%8*2gbQWRLM*X5~Qdq)Tj`0$$6d%2jSR)E-NKQ%W_yXic!LWXUFM)}%Df&~(c@6=n;Y{8"
        b"P&yw9#I5ubuZwhuYUHF2AJeIR6;Uq3%+cM{#GN?KB^wuPP|EEi8s&)Y_i>Z@PP$3hBo!s={5G5P`%|5sh0>*I?"
        b"zn=Jg?;FAkhO(%ciqUtT*3&_Ah)(hOlY3CH$kxco|Oux=wqtxt#&5M@u3#@BpSO>ofLG|1}nyDhh#`|;UdPk4c"
        b"VbLt9l<zhhz7cHPm2}-CfYay_Wl*n;E776!$O4sFp^XTWR4VaxNF^dwFD3230Esh~QLn9oTdKHDR^tWXFO-HhU"
        b"&+ZNKadwy#>kfHi|S-cxE(bXbdtk~@wJJXZ&TEYrn+<Z5tI9;#fEgp<HIs<0^W~+<G+#Ij~QRSBuo;+E$%s}D-"
        b"b%h>A0v5_P_^9BOoR4ZX2VW3b%lxG#Ffy_ZaPfhl&Yr<a7so68&R}Tw3rHTwD>YQ0<3wDQ6}`tvJxN+m~yI@OA"
        b"-Hc!$q~8+#%jZ5EGQs?!1HrOsFFs|XJ-OMOdq@!yW&TLWEH2*@BP$-NnA*?^)5QF{*Mnn*o8(`A!0smC_4Y6j)"
        b"`U#LrQMN(9ns7g4(sy}8ZSKF&+_YF4+T5?g^5eLs~UIIYidDPotzDQO^EMjZMfr?mU|H7c!LPe`xTMQ2wguI2("
        b"NZMMCc(7E|JRXB@w?ZfjWXUz-u!s-T`O}#H1WZ0fYG3q+K{)_(0fF>X{JE;?q~feE!>0?=$zKubN6-GBDFYJIJ"
        b"NIPkf4Z=82RydGt6N;%9rf*A;zsw>&lA<ht!Ty09jOWW=D$&H>u(sCzj9+85QA56>Sf|EwL@O|@p@=Rv!Q<i$G"
        b"3<eklhM?|Ng_O|MtUb+mj)s9wrQ;bhNpd7p#e#hUCDG*VHBw_A0Y!f=F^V<jj%-_d~5OJr-V^um{GVcryEoFK!"
        b"67!5h<S97s^z%VHX<!YxMLgTc;CzF>7z$A9(P|4`j;%isR@kqxDuuKA$Ib$2bG(~?`aucR@2lfo$NklYYO!reL"
        b"_NKP-A13A$GJp{3T88`oi?EW%=sU!Qp3Hd|Dp+a#L@VV|?)iVex#esst@!z2PQNYKrOVX*7M7>Y<fj?@jsph9T"
        b"_<UgZk{)p!{_*d^*Bm)mfaCQKdnf<lsOf#^ldeB({!yDBcKC3}{{t+}dM5"
    ),
    (7, 4, 0, 0, 0, 2): (
        b"c-n1LTMjHM2$b%|U%mSoNzk9O{}tUT(4NW3Njf$H7R5u06uI<%&Z;U`gV0uKvf9&%whMdJqMvqu(xXGuJHGxSY"
        b"Wh{;z+0|+asg-q_NPUJRaRTAbZne^cMtI1g9DbeimcCi*1Feqf1q1w@BwECANLdxg_!fvUgfF;o6o_4%bQdDwB"
        b"pn7D^<E<LF`^?4VBaiRVe)5NB+QGA?yQnZ~fIoX&}t`)EdD(HIt|4RwI#`$$JW(7#_TlR}xQwN#o<837~=RFL&"
        b"6t^LQMtoy4_dAYlV=Wd3)Dach|zEE;Yagf!{kH?UO}MT7P))j=yet9qIxtq5D8Z%^2E_bRMn?z>-OzzdYeAYJr"
        b"PsEh0bJGj9BV;;cY2HhYPxYAL^NH;*GmlLaA#M*%)K(4_8aQ2M*F$T2+jo%JD@Da0&XApYNc@)Jm_mNYIN>-WJ"
        b"di|yjAhHCp5rOZ+EIAtH^*GsKf6+7UMierd<t*n=DXC3miQt-D5bf;NZb39FClr$gHD;7(UuMqeVib_Gag01H^"
        b"BbYei5#V?)Gu;0d%W*~vGqr|4Kr=*TucEvtowc$M%<>D6|=Yn0qDuH?gEBSKy49=r<z>C#32>8RL+?;pUA@^(a"
        b"O>LX#fyB)+@14Wo{q0ScA^saCnK1yt8u~SqFMh4sFS^h2vzRZ>fyg>K+4_piv&5K{87pDSvC5qZ4I47f1DdXFV"
        b"PT%O}FJ@b!eILC+;V)3$l*ZwyH)Ts5hesi<UR#ZFtL={)P<Gs#r{2Nqpy&;"
    ),
    (6, 5, 0, 0, 0, 2): (
        b"c-l==TXMrN2-FKQ<Mg+;iI{=*{%7hg$Z0Z;ED(m>1-tdu$6W2%Wn42v1x6oS1umJdb6=_=jJ$aID_3Nsw7~Nrn"
        b"WO^cB`1O4!lE#po>x;}qPViiJ7oTh`GWm(J5_zW!@bk+?OEbNjLuM$jTuV|#^4rIbTD;Ph{9Gvt8&Px?zzDoPn"
        b"6s9m(=<<$Wevs>tr<oip(!F5?%C&2akR4L0N9<*IW?g=tzfB7fmQ~6NX@^#=LcK@2q{qWg*bA&J5)c!Y&Ei=i1"
        b"xT=|H}RZs1VpL_B@-zw5E^Qpkr*^T4rh9BlkfViYBFB1Ja$^BhVzSMvh~hHaeKwp_@(Wik}o>(m2#=+?(`npBT"
        b"WQh4p?L^i>yJFt6z(?kAM8Ad|p;AF_WZA|YsAVUdD*am}p(jXbj!NBn1e&w9ioFaqNU|%)NkVvv2?0~@P^2iRY"
        b"h{a}!d`u-e+^uytgzv%;SiWoYKuNRKzWF5CPN8%AKXZmWOrj|9KutNL_>Ro2kt2rH*yzYZVA7AF84N-jaf)3-J"
        b"5zN+Gk=FP!c8MjFjH8b)r-X!?SNvrXaS$%1(8pkzzYsMts8=ss~>urAo&`}P752aH=f^!gSO!8`-32NVgeLo&}"
        b"wPXm-{<`s`&K$0rQbdq5"
    ),
}


def verify_arms():
    for spec, raw in ARM_DATA.items():
        replay(spec, iter(zlib.decompress(base64.b85decode(raw))))


def covered_arms(parent):
    # Input is a rooted tree with root 0, entry parent[0] unused.
    paths = []
    for i in range(len(parent)):
        path = []
        while i:
            path.append(i)
            i = parent[i]
        paths.append(tuple(reversed(path)))

    def ok(group, depth, mult):
        return max(group) <= depth and (
            len(group) == len(set(group))
            if mult == 0
            else mult == 3 or group.count(depth) <= mult
        )

    for m, j, k, l, e, shared in ARM_DATA:
        for a, A in enumerate(paths):
            if len(A) != (3 if shared == 2 else 2):
                continue
            for b, B in enumerate(paths):
                if a == b or len(B) != 2:
                    continue
                if shared == 1 and parent[a] != parent[b]:
                    continue
                if shared == 2 and parent[a] != b:
                    continue
                x = []
                y = []
                outside = 0
                for i, path in enumerate(paths):
                    if a in path:
                        x.append(len(path))
                    elif b in path:
                        y.append(len(path))
                    elif i not in (parent[a], parent[b]):
                        outside = max(outside, len(path))
                if outside <= e and ok(x, m, k) and ok(y, j, l):
                    return True
    return False


@cache
def suffix11(n, z, r):
    if n >= 0:
        return free_suffix(n, z, r)
    return max(
        0,
        free_suffix(-1 - n, z, r),
        max(z, (3 * z + 1) // 2) + 2 * (isqrt(r * r - z * z) + 1),
    )


def support11(A, B, kind):
    for x, y in kind:
        z = -S
        x *= S // 8
        y *= S // 8
        r = isqrt(z * z + x * x + y * y) + 1
        F = A.bounds(z, x, y, r, True)
        G = B.bounds(z, -x, y, r, True)
        h = sorted(F[2:] + G[2:] + (suffix11(A.extra, z, r),) * 3)[-8:]
        l = max(S, -F[2], -G[2])
        if 6 * (h[7] + h[6]) + 3 * h[5] < 5 * l:
            return True
    return False


def test11(A, B, d, n=12, tilt=0):
    H = []
    F = []
    G = []
    prev = None
    p = 0
    for z, x, y, r, h in rays(n, tilt, d):
        P = A.bounds(-z, -x, -y, r, True)
        Q = B.bounds(-z, x, -y, r, True)
        L = (
            (z,)
            + A.bounds(z, x, y, r)
            + B.bounds(z, -x, y, r)
            + (-z // 3, P[0] // 3, P[1] // 3, Q[0] // 3, Q[1] // 3)
        )
        if prev:
            v = min(
                (value(u, h, a, b) + 1 for a, b in zip(prev, L) if min(a, b) > 0),
                default=None,
            )
            if v is None:
                return False
            p += v
        prev = L
        u = h
        R = max(1, -z, P[2], P[4], Q[2], Q[4], suffix11(A.extra, -z, r))
        F.append(max(R, P[3]))
        G.append(max(R, Q[3]))
        H.append(max(F[-1], G[-1]))
    v = sum(
        value((n - abs(i - n)) * S, (n - abs(i - n + 1)) * S, H[i], H[i + 1])
        for i in range(2 * n)
    )
    if v > 8 * p:
        return True
    if v < 6 * p:
        return False
    return v + improve(H, F, n) + improve(H, G, n) > 8 * p


DIR11 = DIR.copy()
SECT11 = SECT.copy()
SECT11.extend([(s, k * s, d, 12) for s in (-1, 1) for d in [3, 1] for k in [3, 5, 1]])
DIR11.extend(
    [
        (x, y)
        for x in (-1, 0, 1, -2, 2, -3, 3)
        for y in (-1, -2, -3, -4, -5, 0)
        if (x, y) not in DIR11
    ]
)
SECT11.extend([(s, k * s, d, 20) for s in (-1, 1) for d in [3, 1] for k in [3, 5, 2]])
SECT11.extend([(0, k, 3, 20) for k in [-1, 1]])


def check11(m, b, idx):
    m, j, first, second, e, shared = m
    t, u, r, s, q = [(point(i), point(k)) for i, k in b]
    i, k = b[-1]
    first_arm = third if shared == 2 else arm
    if shared == 2:
        r = (S * b[2][0] // (2 * P), limit(b))
    if 0 <= idx < len(DIR11):
        return support11(
            first_arm(t, r, q, m, first, e), arm(u, s, q, j, second, e), [DIR11[idx]]
        )
    ref, tilt, which, n = SECT11[idx - len(DIR11)]
    d = (8 * (i + k) + P // 2) // P
    dd = [d, 0, d + d // 2, 2, d + 1][which]
    if ref:
        zero = (point(0), point(0))
        opp = (double(i), double(k))
        A = first_arm(t, r, zero if ref > 0 else opp, m, first, e)
        B = arm(u, s, opp if ref > 0 else zero, j, second, e)
    else:
        A = first_arm(t, r, q, m, first, e)
        B = arm(u, s, q, j, second, e)
    return test11(A, B, dd, n=n, tilt=tilt)


def replay11(m, data):
    def cert(b):
        if skip(m, b):
            return
        code = next(data)
        if code < 5:
            for child in children(b, code):
                cert(child)
        elif not check11(m, b, code - 5):
            raise ArithmeticError("failed geometric bound")

    cert(BOX)
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


class Residual11:
    def __init__(self, n):
        self.n = n

    def bounds(self, z, x, y, r, full=False):
        if not full:
            return 0, 0
        v = free_suffix(self.n, z, r)
        return 0, 0, 0, v, v, v


def replay_single11(code, data):
    m, j, k, e, cut = code
    B = Residual11(j)

    def rec(b, low_angle):
        t = (point(b[0][0]), point(b[0][1]))
        d, D = b[2]
        if low_angle:
            l = d * S // (2 * P)
            u = min(D * S // (2 * P), free_suffix(2, high(t, S, 0), S))
            if b[0][0] > cut:
                c, s, r = point(cut)
                u = min(u, (high(t, c * S, s * S) + r - 1) // r)
            if l > u:
                return
            A = third(t, (l, u), (point(0),) * 2, m, k, e)
        else:
            if b[0][0] + d >= 2 * P:
                return
            A = arm(t, (point(d), point(D)), (point(0),) * 2, m, k, e)
        x = next(data)
        if x < 5:
            for ch in children(b, x):
                rec(ch, low_angle)
        else:
            x -= 5
            if x < len(DIR11):
                ok = support11(A, B, [DIR11[x]])
            else:
                _, tilt, _, n = SECT11[x - len(DIR11)]
                ok = test11(A, B, 0, n, tilt)
            if not ok:
                raise ArithmeticError("failed single-anchor bound")

    rec(((cut, 2 * P),) + BOX[1:], False)
    if m == 6 and cut:
        rec(BOX, True)
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


def verify11():
    if 6 * free_suffix(6, -S, S) > 3 * S:
        raise ArithmeticError("invalid axial limit")
    if free_suffix(6, -S, isqrt(2 * S * S) + 1) > S:
        raise ArithmeticError("invalid transverse limit")
    if (3 * free_suffix(6, -3 * S, 5 * S)) ** 2 > 5 * (5 * S) ** 2:
        raise ArithmeticError("invalid norm limit")
    if set(SINGLE11) != {
        (6, 3, 1, -4, 0),
        (5, 3, 3, -4, 0),
        (6, 3, 3, -4, 768),
        (8, 2, 3, 2, 2048),
    }:
        raise ArithmeticError("missing one-anchor proof")
    for m, data in SINGLE11.items():
        replay_single11(m, iter(zlib.decompress(base64.b85decode(data))))
    for m, data in DATA11.items():
        if m[4] < 0 and max(m[0], m[1], -m[4] - 1) > 6:
            raise ArithmeticError("excess depth")
        replay11(m, iter(zlib.decompress(base64.b85decode(data))))


def covered11(parent):
    for depth in range(3):
        if match11(parent, depth > 0):
            return True
        if depth == 2 or sum(1 for i in parent[1:] if i == 0) != 1:
            return False
        p = next(i for i in range(1, len(parent)) if parent[i] == 0)
        lab = [p] + [i for i in range(1, len(parent)) if i != p]
        parent = [-1] + [lab.index(parent[i]) for i in lab[1:]]
    return False


def match11(parent, reroot):
    # Input is a rooted tree with root 0, entry parent[0] unused.
    paths = []
    for i in range(len(parent)):
        path = []
        while i:
            path.append(i)
            i = parent[i]
        paths.append(tuple(reversed(path)))
    if max(map(len, paths)) <= 6:
        long = [p for p in paths if len(p) > 3]
        if long and len({p[1] for p in long}) == 1:
            if max(map(len, long)) <= 5 or sum(len(p) == 6 for p in long) <= 1:
                return True
            if len({p[2] for p in long}) == 1:
                return True

    def ok(group, depth, mult):
        return max(group) <= depth and (
            len(group) == len(set(group))
            if mult == 0
            else mult == 3 or group.count(depth) <= mult
        )

    for m, j, k, l, e, shared in DATA11:
        if reroot and e >= 0:
            continue
        if e < 0:
            e = -e - 1
        for a, A in enumerate(paths):
            if len(A) != (3 if shared == 2 else 2):
                continue
            for b, B in enumerate(paths):
                if a == b or len(B) != 2:
                    continue
                if shared == 1 and parent[a] != parent[b]:
                    continue
                if shared == 2 and parent[a] != b:
                    continue
                x = []
                y = []
                outside = 0
                for i, path in enumerate(paths):
                    if a in path:
                        x.append(len(path))
                    elif b in path:
                        y.append(len(path))
                    elif i not in (parent[a], parent[b]):
                        outside = max(outside, len(path))
                if outside <= e and ok(x, m, k) and ok(y, j, l):
                    return True
    return False


SINGLE11 = {
    (6, 3, 1, -4, 0): (
        b"c-k#a!3_X02qGqZyHGzJ#-B5E09^Xu?$jWGU_`)uUTDqz$sv~YK3g6c9IX!4ej|g4VPGVK@(reOi%ygV*AybYP"
        b"!$EX)78<Ha&qPRUXYec^#CU;9B}"
    ),
    (5, 3, 3, -4, 0): (b"c-j?+u?+w)41+8r&%QF7Z|Ln!U_l6>F!jc$Owg;S<9lm;d|}=MIs"),
    (6, 3, 3, -4, 768): (
        b"c-lQq%MHaa2(yqlGbJ}>$N;88Kf_C#DimAs2ZsO0gpsrcIRxv#D$0;~gd1&5o7s!{-6dKHEi*@{LD?-CmhSq6-"
        b"=I~_STLT~!9FMEfH7EG;!PN!E<CEHsEX}rr||4LtXk~TO8S@j_#7>6zBl56NL54;TV1<|@fOA~2YHLae+cV3wE"
    ),
    (8, 2, 3, 2, 2048): (
        b"c-lRU!41GL2m>ukygOqa{$&ORC`;GSv;o1{vIvM%3so~L%GlJ4>$e72azpov5>kD@o&(l2$Tl&egQ@+=D-1g#="
        b"2K;dHx+b3(eD8)ZXKc"
    ),
}

DATA11 = {
    (6, 4, 0, 0, 0, 0): (
        b"c-pmE-EZSI5~sfMYQNt7E%ff$`|9n}_F>=Xpt6iwiVi3WC=E&@t&zq05+weQZ{{~cigI?_E$$jP6iJc8nc;krG"
        b"MUNpqLgBZa^{Wo{8-PZ>0D`?H)~H-W2s?hYqQGcJkt6(3QHwVovqh4Kv+|2X6(FD=tF6$rKv31!@$jK=(xy-p%"
        b"@09?*>}Kc^>O{F${HPkoMjcC0A)0_3Z;tyQ;V{L=a}r1n@iS76O82?Q>TQ)|&yZhGCJ=yY_@F;}7&*>>vnhOVl"
        b"c{a~muCBx00z-sgq)1#!oFADgB3^pn@rT~k4WQRjlj2IjaDvmH}R8~_~S!Sca@c$c}{gF*nszBuE-qRjJK8YHl"
        b"}N&p%|m^2Ojn54{g#JE9U3NV=?aGf-AVvffmT+wDtMH$JE2e30)HPCOUM11VR*eiJ~gt8Uw%xWbYwV*$#5bw?E"
        b"osPf4Q~;F6P=$^GkADqUDxP*t@}!UIRmUY9U%l!W(OjfxPC78;J6={F)vJywDh!HY2MNts3@e)76~mIMByG#Fv"
        b"tS`7@fql?h1_Oc-dV^$^;m&+H{^GBS-#sb5Z*BA$w)tB`hW%Ru>Pk{fZDmDqs6*%xh%@=^D-H5#DKCJ%8sP<$c"
        b"vW`N2`Sypm;z;5$LQP8zq%iXk>N6;8A$o4=89gw<qa!^vn9(_cVORS}njCUALq;Drxzi888r7H{?!4H+LQDr5h"
        b"y>oV#I3A-Ghqa8jQv19Oz=l40e%ZRw}od+KIO;rIn96$>jbMBE-^;lTu!N=G5~foB8c55T1bE_?98Iq<@<x>2E"
        b")XBBwG8%kD!%2lqMW#DlLHoiPE+mBWUDr*G`#|ov}J49k{9NUg|AlhKER8oj4ODby?K3Y~5juIr5!x2^1QZ{uW"
        b"qHe!OfofZndxB_`Z9Zb`0|uaZFH1q!7e3g^3)2V;+F8;$`?|fXMt)g4(V^jveqzmcpQxINo|N4~j*^PcpJgD1e"
        b"LCtO5^EG(ec)jaM}=CEYw0RcfnQDMNIj_J3dnHUwRH4bzMev_AFNK<Tj?+ldvxuMMTN~NYb@b9m;ov-`zfT7Ix"
        b"SHtE&nBM@JCvQsrYo!<k!D4!Jh;DolIeRl}b|$fkR3$c=U@@Wo06GIZ}s}rB;xc5FIbgFHXs@BI9@h*RWMxg+d"
        b"x+N6@rO-83kmsGn3-Euggfhf#kYSaW*%vF_003;OFtduamX)CG~<_j~AW{_8+LH5)<X!47vEbX9KlY8;ld$!<o"
        b"Nwn2}f!T`%sO@i-zN(Naku^);vY09t%Sg|2KLAoW-tUX1~nzUb2N4r)u0V+?qu^$vYsJ6=kii{1cig!vowqY+y"
        b"=gq`E1RWm|k%#yN8&f`D+w9G_m9R53YZV3Ws1WYN{7}azR#LS_rTA_XXOaj+S@eTo3^o|AT*9%zKO&%VNA1}Am"
        b"OGAYe?|)?6Ug!u7-5NR<#TH%c4%A_RQrMLTrgsLu}hCuOd!X2F?xE$ihKV|4Xq{?u8cLVEEay`h;r1Xiy^8_Lc"
        b"{es#Izqcq7~!zJ=wJRg;Bez#-M<0I$}1bRhZI(C8-I)6Nw3YsyZYmB#SfR(Jt6u!7hYeD!6^#^emme0bCQj9Tl"
        b"-E0VjuoLbH=q=+U!)_G0$o+6E3;Woeg$dDEybgu5<p3fE*@vKG^$Y<ghe0|p0)XAg)}JxhJlXgrF*)YET*6U>3"
        b"T=wLUVgq{s8?8au#oE4N9A4RI*h?k}{C#g0K{S0HoVQuaYS-`5{O5+ZUoc|(n1q=&f2{K&{g$ev}!n#u8hO+-7"
        b"RGDRs$uzWvYWo4jz#J=ek7+k(a2*Ha^)>yHA^f(cUx>)Pm<u1($BMnNNrT*-jnRWVQuph5V?3}6@Q}yI?ube2o"
        b"d^SBpeUG=q(Edv#1k0#;*X@sYp$dy2+s=Hf;jAOppD>MM#=NcMxNvXdkY@~6PWdpE8}Kz1xRUAfxX(N&=6IE;`"
        b"mhfV^S9UxVV%7fl|m>wQFfjVi>gQZ8e5Gt4VI;*%HBeE-2i3Q&5H!25n`~yDJnSYl{1~9q6|bE5Gdqqan#^CBW"
        b"G}Cs1V?E!Hk1;!KwlU{?w(!r`hQdo`j`4(~=}H1!Gz+|@LJ^V0-w%-oWcZOqluByG&jlC*5h$Ewuc=B((P>azT"
        b"hM6=c#Y&<<OHU~yBVN!=Z8()|4zBevw9Ux5S6=JX&a?Wi_KYE{G1UE3;0S4>5_BXA9ccs2E3>yK+rp`C?w$5r-"
        b"*O}C7R^%d%t!t{%FiS;kYmn4HBh-oo)7A)8f!Kx+YD_I_)T3g{p@9S9L`9RcZFEj7o1!U5x{#vfQRRye#}s0co"
        b"!awYr(-6@+I3Hl7QVo!?W6~3ZsDD}IhXBrCflJRIb<*_AyyijYHfjI=5F9QfMBb`ypAr)-45J~B-~617(p|}yK"
        b"<!I2B-_pDV^|VUX#aO8d%6+DaCS^!cF5n-qg(osMjU7WKLUB<Av_ehIV{=EjwMSEw4p_(W7IwyjpGZdcluvErc"
        b"<ITRiG*jm2~zL&>(=Z4erWa1*PU2#?B)3zDnKA%f%}=&oh!yV=lB5iaCp!&SCQ<C|1lNWP#iB<vpmW=)Nc?MIV"
        b"+XxBK=%3RPBRwfq?xn%Epm#wkm3Q|;c#x7NH<q5W&u}uX&bvvgJt)9=(WZjv|@^h|&ajIZ8a>RW6$A^?))_h>="
        b")@Acg44Q@4Gv>kfqNVfs_tdcTi>jr%Gm0&wE8r^8-_Aka6R~lZs>PF7D{gin^Vscj7E_3Q!5SlSv8Bz{t)@NR="
        b"3Jw_-)6Cv7uV&s-l`cC3W25j5coQ7eeNv3kgNzq^H6#{vmhK)zgO~I9m!V-SGgd(AR;7()KJ4SO8J$F%H}=f91"
        b"sNfn|E*X&0DH2=of~(Plmj$^<@>Le!Eq5!VtW!D-c`rx>N+g91W(L%NdF|`I`n+e+gL8px`RMPr$rFa7qHmf7M"
        b"le^T3N^$V>xq2}U&rem)1;l2)#fF=XMTG|$iGe8yA>iRA=Z8z-MmrU|E9<L07#p^j5_I-Ml==D-PDVuRCiqij!"
        b"XO4tt^5KpyaZ~P$`=x8}L=-0!yQbX-Y@ZUzK;Km6Whe{WZbWuGUQ2%@`&C?Shc|PZw1fcT?ctcTo;l#5uXW~Wn"
        b"{FMFtv(YF}AL%gW6~Ux&aC}cP1X2Bg2s<5!W1LZ(e0e}*+v8lnH0R8{7<XchaU@L{2QXr05PGMRuoB^P^Bed@s"
        b"6L$<aML%VSM`TH1fay7Gnn*zcG7%t!DOD5rG$wvhbvhgw^2LI>Fnh=q9N|x%ZQd4c^_Haa)|A;5>G*BF{ItZ7W"
        b"h&J7UDGJCfKs_^NUI4=j9YoA?e{`x<@vhkB_Hl{mQWGg59HoaNPqbemp&rfVJ$E(bq_v?vViVBNNx%O0ykBts|"
        b"e!M`<?>_7yJt)}?2@MEma-vIv<<Mnv&)<<nVgDJwzt6O-}NPqG&Iva<wIuBRQ8VGypLpEDAmC|tcfCQLlj;xA`"
        b"#_Qai#NlX$qBbpj`XkK2-DTGpe@F~n>@1SPq6GwNVq259CMDCr4<?)u@{989+?2aMqDeCuOl*ao8J3`9Mz3qLv"
        b"2?wpVIF*QEdLz4Pz|KzggJ0d0$0N0FdBr1mafki6(KG&_)Rb~3ir#9d)l0i?8<&i2U5v!YOdi-3ZGZ^!=xm$cU"
        b"T;Gr6~nLSx#D2NQ<xJx54>9NX}1KLUen`t^C}F(v^t5{c)HinkGgKJbAP>^OaK;X?3Ojtus?}fINaBq<PXvSVg"
        b"7DsA@D2CKzE#sQb9okg$p)Z(T%>2B$4EfcKJSJ8qenRNLGR^=F=(vjkldlVK_=TgrgKPeE;#X^#{ob8ZrFAay8"
        b"Q<6#|1(Ba#1SF=IcR!a*(WLPY_6;an8?yX0+1Jy;s`$UvJUePB$)Bc3TJCLU)BA;$~)Sh)Le5YTG}Jj@737eO@"
        b"|!{BUKX&#AJPom;%)rE!aBRd?iaq!9Fbm{#W{u<`QoV+mAK;cf&jlctoKW4i<eI=gvUdV3lM<V6GVq`Z|Pd$co"
        b"JOuX|SWcE?>MB$@Z^{QBw6Udx3Gdo)J;s{e!cVmE7_L=(h@pg(Scl##R@hS<=}0!M{A@>KF(!a~+|~yKqqm1I&"
        b"~0(DlJ1-Cf2%IJ4w}44G>lYL^KfW;oxN85EmYF8xsa5cUn-#bt5CljFKVui4pm9ytUpw88DaEdaVJeaw9lZM6x"
        b"j0}SsL73CbhST*Q6%p8n<Q0U@y~J$!OI(>YYbh#0)y5wOtaL?YfD(cXEdVlvBupgP8EtcV`r2oMiUy78gIea9|"
        b"*~G%)1}zGieDp1nK^6(o3<?;NK>J4Zfycj2^MMZYh&Y>OiBJ4^GgHj~_ImkV@#!we*<%W)LW8$@tJx<=!>9p5D"
        b"rY_JQbZX`6E(z749mbT?AEw~EG%vp9qQorD&zN0aw<_zvSWN=%B5VN?Dv}HY%%~_=9sWWH=OK}G3CNz;7hb38E"
        b"U4K7jV-xcqH#Z~^kI4<6ocl&QA#zmWT$Bt1I_S}2ckku&haPQm7(@>V$GRw9COCYF`MWOeEQ>{3<*hYpTBvFH7"
        b"Y_RGapdIs@Wo2BE^1rgBw<~^ndBT>E>zW;$dYV6NKhI}KZBLHi3JnQ6B)T<cHC)C85c-a;(T6p%CeAPK>^lv0h"
        b"|EyIdqZv77j)PK-VPz=zkeOh<zB%S3D-#SUD{snTj@wEf|LxHNn*rrY(gtHDpvqFWyjYD#1(J+QoQQ0)&W(>o2"
        b"9hY7x^z0S>dS7*<UCuUXKjcypbkuJL$M0KB1JJ$)@nJ*UjyoYKc^{ZA6{5$HGO+*LKruH(6XhYNd}^rL*)!{6%"
        b"gn_quHkqjF!tdn8kk{(rK`F{Dq>Q`}clZYGlW&8?9E^{kb*`={ddbiZucw-%ZR$`ZW9q({!fsaS_dEZ}Lc~WIP"
        b"Ugs>c@SP35eX)8+!>@n0vv9A<0DHMToyq5aw8~Npk>#&F(yI))#(0n~T?P@;&`o6EE4>1xki@si<#H7+lG|cPa"
        b"UE}LEq{9wzj9d!aQPm^dcDk;-0b4^R=+vXj}kww*Ry!<pzP}9lNB@jXzU01Y-NT^UTV{DkhWZfFQC>0Y(D+YOm"
        b"B#sTy)7D5w4hg`oUR<5yQ7ss4TwrUD_o-afhGf^jrl_EpS~^n#Fs1fPU?;i^W2}yIH(>hYK21Cf~V*_xKcV`~+"
        b"_?-ou1X+^#M=lEbFI`w~a8AC1i=zLT^0<W#1-NROuBq;JbHxK9u0y?|%|!ibY#GnXV%a%;nVI0(lXXJT==jOPI"
        b"OuIH<Vg<~^0pM(ywdvfYDxEPZW^-|90rz?mwK!|O}ye|y_)S2*WIbm0ZIHzar$-NhO7Kw0L_O0z&V$k$bz^*k^"
        b"5EH#^5#84DzKX-@?OaA|=XUXz&r@Z+X^cFZf5EYQi%H+qS6qxneNor1z0Ibc9v;`}+3DZnYBm-B>wQpqG(N!~G"
        b"nay&eQ-10u9-xyHn{1)Wz8984PF6SKuH4LN~4CY#!{DXMvo?wQF&|2@61~Uw3SMgo(fnL<9c7|uKr{K_ol-I5n"
        b"e7Vo-`(r=?+Ow6)r~52=wY%Mt!vnDyckb)=eNgK`vfIiPp5O0M`4Qcmqc1Sma*0)SQe&4R;zy&aS`C2M~50iDC"
        b"pdc2R!=XCn*0&a1$t>Q!h05?IqKWrKWUX4CNS|GRgi5Y^)zn(yqFckzEE_rF*XIDr"
    ),
    (5, 5, 0, 0, 2, 1): (
        b"c-mc6+m7QZ5Cm*^AP>p&`4+6zIwQ|Y`3W2iPNZ@6ydoWmZ{Mm0JKm!ZXqu+_LV=Z5+H`&GtPZC8vX;VVZPRCqh"
        b"5_q2cRABE=RQVJMYN_+SyUN9R(isgk;YKD;=1fa%!L>h&{^Lg?A}W$9Y6tzpEj5%=UlITmMxIj(?nbwns)t@US"
        b"s6;N8ODnt&1w!L;=x=1wlUzpfywo3HxJI`ujK`VlFj8w@+%eRW6x%iV46|LZeu!lZ=)TxRYSrC%lHyStt1oYH*"
        b"STY@EBC_KNGO?A1-@mzs1oEOD>=lg^+uFVh7qpmsQ$AZt*1&OOEd{3IaEA+jbcJ`wfng>)mcH*wOxA&N)l8qN2"
        b"iG&JTa3%OO}o5vR>Q4}c;0~?7jViNK=Vk%VV#RII1gbqB^wfYh@tP4z>R1S+!p(?0mal!*pSx*-?FP&h3FeiJU"
        b"ChH)*P$%b`={EAjn~9K1J;xlzk(0IVi{MkCeiRCV%%N>t*8*lXI3X$Y12P)y#(eMVAe}nN<TSlWOQP+SG$0GQO"
        b"0&q0ewk=#L)}(l)vT0DmDv$a4CFw#!jp;z4B|EnBiKz_`P;Zj<BgJ_Q)x@!GW^#SMtaX>XD?5eIpX^02`r5Mt@"
        b"?sJl8IimLy=)RoQ+-!%K&h>#~9oF)wt{}KZao5-ukb}@23v(eyNEH)L4s;Mv`5$`*q3glO0+Or^`b<bUrV*AK_"
        b"Y`D>0^R#Tn2{H#lm88?SOP`6^i%`m3`S?m2lhcR1kM@h?o1cc_*-^(xKXLUmeX=pJW2LP4dv@%i-27WtAA9<z)"
        b"4-`(FK`QL=?y)*wxU-Yi1<JkPeeZSl#0KP^j^MX)R(u<js>1q`B8X=cc!Kf&4CDqu=q87{nRgqpW6QuI0!1EP@"
        b"GYr3__;}z_KLVP(ywIqJ(o}LWAb)M<uoa<48DRG0y&#d~WqMA&7KkeojvX=Fr;}cm1Fy`30+Z|oGBFw?&IFQZ_"
        b"sr8Osp%EdX1~IGhr;_1E5k5<Q|-?4ScD=X-otkGwZwag^h=PC8&m7{D4WHK!UJS=h73z?)i3vsaX^5<xdWn=)x"
        b"|Z?GuFeUB3cQ~pLWX6IL+=plVuc`)#iR?>d;-KHp1eziHsbE-7twwcOOK=VgBOo4>SM3@Z*Eu+4I@a6fd6lhx^"
        b"tdWM^!B`vacGo3op%Qd;D}hT8L6SI+zxTDfJ;oi0bb7Ix3$O#i$$-(+Vx?@6G3frdligfgq->$mh0&Jt#FEasm"
        b"1j6{*<?1m2~4>~@*a_Nwu)qm%OS`2*%r%jO@_FVq5A@e0I7py&NUn_$`TYkv@0KJh&)c"
    ),
    (6, 4, 0, 3, 2, 1): (
        b"c-p;L&2Hm35*A5G2lv6g?z>PKL|M#boSXa5H#%5K1}t~31RBfxzV&`pMM{+I^dz0e7y?C+Ri*l`qFkv;X;aJa$"
        b"m2FvHqvds#iMg|<zl6*i+HFk9<AF~z1k71jXNGJMnc~1_cqhm<7r#jU6bgCx@y#8z+eNfg}_VULW2&$gg`W0z<"
        b"cmEY&us3$Dmb^$FnmvO@ZYw1R%PQsoTDxNto$WXOe~Xtm~K#EvmD2CfHa7-eNXp(f1K-lOQYyBtOdnNo^r^l6q"
        b"(7i6J4H&^AetF=`W|XfDRMEX0UQ0I=*a0G#JE05)sN)r=24u<*Rc%;N%23VKjZ#~_0?b$XqvqDm;3=~0g)0@U;"
        b"!kig7HgnwpKCl4Bmh@`T}8i};UOCCc#vn)4Z1`^{6jd+gjD%;Af6DfLFqVL5p9ey%_uB-kj!MAFbF5Q~E5Yj@M"
        b"Jk##sNa@zxEWAx;URc=dN;X#u?;!JKjun;MQe3<Fp-qFE(ieC!ENH?B8$Uu`Hi6e^R{}v_$XA<&eIMSKZBO9Z{"
        b"2-JImj3&{tHnCh7x6tuo<{)?XcVGE5r|ASQw_KY%Ww@ikDfr%B{rRdRh@pN?Qo)4WQxR!Bfe-K6LymCv_P?ig|"
        b"o}P$^#LGlk*aVBS<Krf;Z4E1suDZiHz}`7C61gj&YH|;B+=cGkH+M4rCdW#;O-J7Mfz^CI}AC1=?htkQy*Z@P@"
        b">eq0HjI2!-Sn^fa;Wi#6byG2p5=EC~K=>hoEfiJ>QkChe0(bRr2f0G|b$BL&1J%B7NB=uKyR-WLgliBC(~K}LB"
        b"y%c#Fd+znfK!$b8av)i>z>6dt5gFikNPfUP}N8X~7W-jC{R-C22u%5&b86$a-&F;hg0*)RrLJ6<>Km1C!Xq<fD"
        b"RmVxd8x2H9-bPfh8K=x6XNJXOx))cTz1Z5mCrIpq@z7@m2!$=6r{ru}M2aH*S!^(g2^i9L$%IqKCS%CSl3}VYt"
        b"}_3ApKI5FD%WC#U8-Qs=C8H(lhH9WOIA>0N|A16P+|ct9^LF4tE8GrM*`5-+mf0@;+&76TkQ%s!cAmW_)d>iE)"
        b"wLCG4Q}C79fQh;mC1;qzJ(3i+%|+7`FYJ6@g-bG=n<SyG{A%+(rTmIbUw2!?G;GF)JcT%LNP$#pOxfo?l8V>Nz"
        b"XV?S*m;UafkvPn{wq*UP@|H$v9+8-{P&6zM#TZ8HZ@=!wbRgj~NOC!N64s(V1h2^f5I=*92DQ_DlHZHW{Skx_E"
        b"@On~-FVm${@Z-$vz9iA3)H?^s~Stv{8QX`A1wv@B794>Y6KIj*<s(Ir`O~nY88b@69h&e4+^kle4BZZSOoEo9{"
        b"(W&XI1Z3ps03;H@G~ucl4Qup3uaLR)Etv|LZ*uCDoc-wa5u09l=e?3SerQx?Snn|fn8o0&XSVTXVv`tv04mL@g"
        b"8wYmNL-C9AZQ%rjec=gVo;Cdn^Bl#VRKIg4$j);Fr@Lsr4&0kT%E+YRK--6XJq$XP@TF|3yc#?Qy-74VNVJm#z"
        b"=CkLik~*lXkG<c?SsI@UpkscXG3Y02Lk64ne9x`<Ef>iG?5MDbz7$>m~b&o(s#1UESo^s$kY84Q7V;#!VvxYS1"
        b"k=MZRQ{GX)s=KqU5<f1AEl>M-pW1%a$nd#HnsC0l9}n53U}XaxOkN8&PnekZhcG-a`kx3hTFw|^aYD0zpI9@xw"
        b"Fyv3l~46v=((Z23*iO20|ibacSaSc|@NsNEe?u5k?F4;^PAMnGY9~6%~WHm4^?Dp;;b!1YD&Pn{tT<wUvk<^fw"
        b"15eL0dulh45*8K{3&{}BS)LY)zI63s)!zeZll6|z{Kn_*;W@oa*m-!uC8qCiWzf4oX_7#bI*$Xc<kW8>4h7nhq"
        b"Lx^{7wN0VYSF_lA~v6XsTq0TX$Ch}FDXPT{de`4efHL0zZS0Wo5(c3nIV%2m>HEYXG9s_aOV#=^V@)hL%+jIf5"
        b"D+YM_9&8^6D6>qz{zBVyIfAj#p1qbz%leMQA~h+EH<nhbr)LTST-uGQc2Z6+5!U_a&{RLL#?{(5NQe*;u?rYVE"
        b"oz*Et_k&9TxXAn#2}To4X#&sCcFJr*?vDffg{4~5q?J@tSm>Ic!TLqhY?wttqr=Okq$yM*WVBGpbx*FFnTsKj#"
        b"xWsJ_xQ7mDc;<ze$BN28T(K7?6hCOpfC$+>Txa`p04Hm3k8yU=*7h+6LEmxAP|5j5{_8l%(+b}H^MldeJFbA7@"
        b")mBO>E>!L!{BmQK!qC)qn{K(%U|Y&dYQI*s#td1#vj?=f`>>3=?AVE|T(&9zQbYH!JWsY;xF**2xp?F8Ko1A%2"
        b"yV+@nPg18X+MxP+IIu0rCO1aJ?c6Yu8POu196|u3yDhQAGo~Xjtk3w=;K4){)4eGd0^}o*GFFTxk5Q7{(rV?Ew"
        b"B9@h2nly_+Sb6NnXE7)~ifS-(zf=Tlzp_EuDGy@^vGB`N8pUmp-ZQ_ggy0rH?Xou#J_|Gb1a#TYm;sd}5AQhhy"
        b"8w7abjm$=F!c+H}TS9|`Fs+6x!mGo4Q9l-kK@wd<B`I-ow~FQ;w#R0Dwgare&G)SDA)(_DS9s_5LA80o5RSzeB"
        b"$09ob4e88ZjEn}IFb4|%-6`J0rVJN3*3!g|Nw8`i)-Z%=^fq@eu*Suq{3trA0oWUk*E$wvD>C}h%AY+lWe&+I$"
        b")YATS-z2p7MD*!asr_)PB&SZ_JqVMOs_N&5<n|0Oq+meK`uC@rr*y{njV;vD1W;kub7ISnNysh3eBEhtn~b!{H"
        b"smQv*WV=^5Y9gK%h~2eEHjIwR+$F;*mO%-SpL%5j=au9vMi0X2K05;@h*QWu+ojxGxR*Uvjj@Rz2#NGu{^Bl+*"
        b"xk^27y*f@a98oz7w!$6Xl#f<d+v3+RV+)3w>swhJezcZ3_zsy$$Q~o{CcK_gtRSM7o}9z@O@JR@!^Db6*v3qc7"
        b"`{1^4xqZuUkf`FOat4t=Bl2W@kQq3gAeD&Wii0VTY{*8"
    ),
    (6, 5, 3, 3, 2, 2): (
        b"c-pO3PjB5e3>R%lhnLF^`#6$=<`v!ph8=coFSY@xJ=k{v0rc7TBPH36+Z7p>KoMpBCq+_;B1K)VWxI_=wysYG>"
        b"nA8hwh`OGRAF@^)7=<OSmP*oQwU??Z5$aj-sn%+$5F%#xrw*+6H}eZvVCIGG%1?KNvm;G<J9Yk6|xejg76DYFI"
        b"m~_B!HKZUXmKgCNN~n^3Y{d)>hm|lu{C}63*~G)xb^hA}cXFjcjO|cpD3mviYX+w+!Oc=O$sT6KCM%n6=8;f&d"
        b";p{lOl>fhp?@igQ>kOO$g4Z)Rnb3oe&$IY6S<nfS9J6POabO%=d&%{fp294Sn*1;pU2FPMDS)+=kvJ#o~W00zm"
        b"5RhG$}&E){K?k^}1&9EF8q!i!+lk&3=Qcj@#RtrY%zny=_0=UUpFi%(v&SxxBBy~DuPt+@O<>22ROg^vxY%dX="
        b"KZSh90`ORu&!+WJ#kyVO%xFH|UX}Qd(x)WoJqxtgG_E_R=3~*7-}W^6=5|ACnC_|9Pop$M6#Nt~Z4PuSZ7!!)U"
        b"XGy+mXCuThC;?c8}!aG1WHQ-hu?Naql8Yn*G4Qo0@LddWI9YCRJj<jD2Ap;2zLuUz@UOCQ2{?J%xpGvcBX<A0%"
        b"UNW6|*Rs1I^fHtfDc7Zs`|DL}-`;gJppvi5S@AD59cv=AS(*HXvBePUt~7T-U`Z)~Mzs6jUF(egV)6JG;Pmkf;"
        b"K%YMzU$Py$D*iCN8B*4z{$v9Z<P@`P2v<x}!c_0HbGuCBZfEC7pj`4sXU3&3MtKF$ADKzl8Hq%-lY0v+F_VX&u"
        b"4#*Ot0-#ORGEN2u*hvUpQwqMfnkS(-IS#aTn9HnAP4Ro~*P<J!eK`8>hYQBAFoOLZ+Ae*LHHntkTdvq9m`6_+;"
        b"wYJ&cpN*;T_)wMO!uS(zHfrAfA<#+l%Pf%AN73(716>*;Ki1wWet3eDjTpo_I=~gNv|~2MQ{u=h-vxA__BlD+x"
        b"tyaw3*$i#wDZ+2ct=V9lJ8RYqC1Kc475b!5r9+WAr16A$S~lLc=*t>FBI}#*x>FE1OrZ{TKAFVtFQHoTwavKA_"
        b"WI%_3&_gt^|&5rMSUK291r@fz}mZrESH%xM5EQkHw{Af&|8zAinDmITLY5;93J;eoGd<2T6o?HHlIP+J0a@;vP"
        b"Td1f$}SB0Nv(h<w{5@(o?Z%@<xv{CvS10^ce)r3wO3G8W>&x)s)q)=jst&W{|%JGZyEB44HP6(<S_!-nx8Ew1>"
        b"LkgDc-lCe^sfl!_^@Kjm64?H5EVyQB)5WCm<7|Q$e3dr@@{NP{lDn@yNgi!AY2E{Ck7LI*HRd=I!SN-OGe5Dp+"
        b"iL$_xRytm$z1>cIR~l_U?sMq-?V!uyXvH=s{D(GB5s;6r36}a*u|({hmuvS<KBY0bs*Bshy@~AVQ}=J)l(T6mT"
        b"#WkVELQY@9JI4H9h9-%J2LN;r$HvFJ56iFyiqKHQbc5Y4aDuYI?Mu*DTLChT)ik}Pn)X^8@=IwVvuwWzy5tw{Q"
        b"TkRVAL0Lak|=v^R4h@9!Q_;WfRd%pT&^O21p|)?<BLw<MR)sUjEh"
    ),
    (7, 4, 0, 0, 1, 2): (
        b"c-l==OO_iU3<Mf_JI;NeXOhV>nN<!j@Se2t0a*3fQzg;1{rZ6rlB)E<A%>XBme=|-rZ;SFXQ+SvB}ld6tJ`;ow"
        b"Z>Gbx#7FHSSc2>E0z9G#I#K=2w7qEO}EqZ^~ASA8X}hS#K#|w=LrpEIW1&}(=g|pc{$8^E~Xcob~F>(-{W{FkI"
        b"&D~J?#*G#niUh+7ga^H&|nH+BQiE;%Nxr0Q`rL!xsonx-_tW)yFb3#`8>Il+W-nZ)8=1ho9&CfmE>jITqY%iNy"
        b"?@K8hpU-t*TxZ?VCjHdk%pTZjUo3V+GfDze8a%OW*Nt;0&T+<S-O5W%tc90W(4V1^4^y2H`a=rMKL1ehX4i8OG"
        b"--dA8@w3ZlcK^ugx#sdLI?pq#&9V;w1hlW+}j2WQdX9TVasArwSfffi$(LlTQ{h2)?SwwQ{hP}yyoHzw>Xg6fm"
        b"%+x_)i8X>sp%+U_zzU$>l|}9)2ESPs@u=1(PHy`Oi<nKZSO>Ez&FWqm?#UDd8WNQP>NR*m4V<h#5rRfVtdVuVs"
        b"iF7v0m8Xe_;45Q9v#-#^~k&&a8YVJl64RoiFX0DdaTE6w;G2AwR9Y5(<{79-xDL7z3_<)<pM5#fly%0)D+*P0z"
        b"6RfK)ss}Yv4w@jx>Qn@6l^!*}n7^V`BwEdYjrbTQWn!z{0@_W4KZ*NqCLH5wq}PSdpF;kTuFStKFXmp2`|$1qp"
        b"Z1YlODppeqVMS^kTky)=YFV2h-&Jo?CdTD|Iwj;y9A<FE))*$T|q>v-X*H*a@+w6&D$zxUFvHaS@c)sILLH`1b"
        b"V7_}82*c~A~nUz&}1&q#(Yh4BQL9kxf(bNqv#XWpZa3=fzj5XrH"
    ),
    (5, 4, 3, 3, -4, 0): (
        b"c-rk;OK;;i47U6_^pZc6OXrZw{0X&NxdT*gybT5rP^=fm7#WOrgYN$0<wr`1lR9m(ea*B6REv6%ltfVysWeiNi"
        b"j$N-lPQG^sZ7QCG}Z+HQ-@5cW36i9GZWb+r9TRpG}StuCt9o6=s3}aK*}^WHcnCX*wmqVlrthu^igbO>@Xw10q"
        b"qV#J`0`2=REryCq?#|K&_LajFU3eS4lwwpb=CKl!bF~;?n4oo^sKroEQpt3ZN(%MXDpMQ~INjq@@!qSE1lrG@V"
        b"j*RO(ZY7<C=toC5r033TY|EU-r-d2xZ}1kfk7bJa`fE5>jcnc4tQAgpu@9xj_2Gf-3Tk?%hc7lb)G@sZ2Ifatk"
        b"lP8BH8+;L)VQA9KhXi$;Ti%9+3@tkYj#6o(mqgr)0#uK$1otYj{CMJY8U^JtF7@D{IUPcfKk%*o+Y^Hb%Q7?Nv"
        b"p7@+uVGoJbB>@vlfMp;J5CsBP9;C{cJ*)1tAUIniK$V<A58RW@4X&;twJg=LK&2&0mH}wfA>2Eh?8)W^%=q2om"
        b"7my!V;W=|IVNclp*6IGped5;6iY6Zg0OIEr8}%KS{D$dq<|b2q(y2hLF0A?iCPe(Clveu3=9mE5pwiTGALdUWm"
        b"TBWPB^;bk7QAp1i(i!h}0Pr=uBU!*iK?@8xU<O?<5~7W&|vmMJZJsK35Eu{$r;U(rs#!eRL*66aaraxXCkj?<o"
        b"j;=Yud`v$XPNk?KOkOLt0F$$0@;x1?7|tgj1Hc1?*CsZUoZ=fVK`S)_pI;^BeoRlZstF<?uz<VBRV1ROL-OU!+"
        b"w+@saQko1)5;M!>bt{z-DtPY#CK5ToyHd=#Ry9V|nrCq0yx{dm7(pOyCudiA`j-<}G*g)RstaXOrDJZ<xj_;_?"
        b"`!bsEEkL8v>o`$t0@AU;<`nu`Irq^TS>8uuH?_W-(EKTE9o^_Y%Ue7Svwc`akJ^h^L&skf6|y_@w2O@1^0AJ!q"
        b"E(h}-JNu=wmRaJbxea-Tov!MTiJ)6u>B<mFuK2FK!YBCk~^l+&v%yl;N8zg0eHCk50xF!na67!dXWBw4{Y!M0R"
        b"90dY=6mfZ%x1YDf*pW3O>vPJyiAxbHlk|Ah#S5skhum{8d$~tJFrYxx<a1bQMa2;ho!kjm;&cD;TIP2;7LhKas"
        b"3DjZDL9tpw5^jG+bC!r!62=f-FsMXKxAg@YV40~`2gsi+C>8h|%wrS4*5rJ074AxR6^9TuRmSht&NrYc>%1ami"
        b"uUMNNbu%hfb(J%#fNtISaq?2T#Z;-*98nY6gk|${DPP$fVRoq6(QSC~z<;rRbJ_2s(QAg;J{F4oG%5|2gI)Ghg"
        b"rNgdMuBC3E6Rw5ZCuL$?M^hn2F~Vimip#Bt>^+TX)!p5pw-ftQ-cG!i=sY`_ZTv$#2bU~fmn3SD`pa;FCcZPl4"
        b"XCw`C^`3%q~{p<;9T*NhPJu`TBBA5lVAdp#Ri3e!1Mf}o~0$xsI?q@1@#*R5lTstC}+V=gDSnbK~zJI;B@F}_G"
        b"alW*bz;~1R2pn$CdUGJ1eLnB(G!Eo%T6iu1rs^{7PZ={P^6gct}J_X<Q(u9edxr1C5CA7*)Q5B$PE1>iihRW=g"
        b"?FoLu!1ETlDrPCN0v)g+uw#FxNYs6cl6xOU|MqwcG=kY}p@u?!2rcYDI0Su~qvJtraN<~mZp$J(jF1<AHv2aBq"
        b"cJW&;-USUeSZcFbDub|s{E1^ns%esv-9nvyCBq$`%Yk8?fxj<r)+f>Z{HuKhhNJ~b6&}H%8;FoBBBlQ13qI8#>"
        b"7fk-kLPG+I9^ZD&b;s^C_2mcgTec<pC?E_?axU7A<iR<g#cB`?xRwCtgk){u;&2R5tM&d#3ja;+k<0$IYWaG1$"
        b"djI8oF}4yDw%xjXgu9DZ85Zg)!5*E!;Z#LC3DaF*@|^x$9vf=?PX=;S0jx(&pk)j#U$Aw^4cbm>1C2S3d&ec03"
        b"<^l_W#IibaSRk%y<i(MhO?ln9N5zNfr0hx`@65ZbvLi7c6havI@M9>JJfB;l4$tM^Xt2l5Rf5IARY9-6myvI`s"
        b"p|do8gHec2>K{K*Wo>=G4~x2gKzoNe?XvF+bnsJ5;h5+B?ga<XfGz%=vfU&-2+b55^9Nfpj9fT863iqzn{z3t~"
        b"axBX&2Vs`+y4>Z61SZ0(w-1tk9<@1#G80T+P1!rKFqGa(sC-G|TUDlSr^35|3cj+SCQfz&M<w5)v!`u`f#w?M)"
        b"XXoC5Ua-+!^mhJ|(P8lFmi5sD{d_jtmoswqES#A<GPZc`nQ2I|WJRCMbeg!K_uhoA!CNkVbk6q;ym5Ns3-E07-"
        b"2Hz%Chpq_Sc>Mj+t{dPV-<;=7^raZY6h)heXCKB!Rba{PdBDPiz{_M{{i*RByCUXy}fi}r*z|6lVjD+*YT~%Ga"
        b"VjyG}(a5)(#^|LktFNlMw5MH!B1+bpH`F>;in>_x2{GC&Q+n$<X~DR@=_jmR|v$PNBL^rxRh1kTO>1oI7Thc1w"
        b"BTM!+E^2$)Qga(sibeWtn?-=O@QM@qMH-U#$U2gw2Z(fI0Qe0B0hM}Bv}Q)brqM;_`+m*0+WNyfJ%FLlkzwtwI"
        b"_8o)*a*k}M74Pc`I?9B~eS?}K~1h4qoJ)R9@39n_5xuL?7Aw*^$qGBjJKbo0CDrPT&bnAaL-0}}=<@dH$C+C@e"
        b"qQ+1EiaJ-~1=>Nfex-pIH&#dR{b&4>b5)jQ%E{hSAbu7^Q<pfq4`G;t0)8hS4b=1AJ#kM(eLvN1#l15!JW_kdd"
        b"S7)ln{5dpI&bwaHTy3!Fth&vru7uw"
    ),
    (6, 4, 0, 0, -1, 1): (
        b"c-rk9U2o$!&XQxl#;?t9vEyy0^OoeP2{3QI!8)@*+;-8q0vaqXK=wS-TX)iJ|M8KOWXq16IB9yf9|0U&mPv}Ds"
        b"1Hh%;xLDCw<mAsbnma=!pEo&uRl6T0-yUy=8Q7@nm8du^!p>{f&~a4E&{l%0=Rofpg$r+r=L0f5xn&sFYt64zX"
        b"*Ujcf62d=JPosUGwXI!XxMIJfsUEy$b}trqq+fStM@nC&2v|B+rrsBLC#vEP!ajlY}Lo9rnzhT?oGL+ZQDLlQU"
        b";?zyRur$9@JV2U5840B(^WFUU!F0elb-VJO@=r3q;{5eR@iKeNRGa)yv03v$XWyAhbABbY$qeDTcP#lpP_8BYp"
        b"cxR^`?#KVa2SST=GNfJh-d=ro)$OR=uf+EpUgwy{K#3i{1K%!E<7;sS}zE_o1n!=?X7}tkl8!drC>WoqV_;g!-"
        b"Oh|}X=CD!1vdo6QV#O!CLAFy?+~chPunYnS#So6Ah1>hLbIV8}J|QWGt!`PdwsI7tL2nw^SPc>eA`T!bSi-}Gj"
        b"Oo+O2oe}eAM3<!6ILV&bX8%QM9)%Z0I(lMR}i_<=vRnN(z@Eh!4=RtJ97pDE69CnGI<5iGT~_|vp1b-0nG3fVr"
        b"MQ0C9owpWz)h5#<MnF0yZvs(^*-QsA7DA;z)1d<py3D>K;~x7lO%n2ETg{5iedCPj9(P5=*X0f!X4j-Eb^QtQ("
        b"-c3D2-z!1GqV7Kv216zP0&*d0$(wgw$nY27eP7U~}ROttGp(}9ba1RTDGRDlerB;v83v7RCnrHqhw@RlW<Dh{N"
        b"K0f>2lz|R!rQvFX1aU=;=tb!*2%4L;OV!#o}45C0$m2wEErCfsZB;-rUUJ7Ja#ZqQ2k!VV>WDHA$Od$n?ln_h>"
        b"#7~dxQNs%ql;G}HnGV5gG)SjZ$4|8~g`&%_mHlATEUa0OkCg;K<i>ZF-I2DF65dzbHELRR$L{Wl)Ot;zvU=2N2"
        b"k9!+*KuHt2Bi#k)KS#k*)EWxm?2NzFK`J@@(@N&=tI*MIncOKd0aqyd_gUs81@`LihK-06CJG_e;7Fz?-Z6_wT"
        b"0u<8K&wHDK^T8p^f)3GB#wzkb+}pIJ9%0$2|lq;!<Sq0APp@!WhPvz4+3a1fa#vJN9r{1!JfO3LsXj2gu@tm>#"
        b"C_B-)@f*@%#cL&_qg4KJ-s#Fue1GWN_aBu<sET+v7<PO<y4iciRbjqM-u!iia&D=sB#l<yc4XNCke&_7<5<rzz"
        b"nU;)OH;clTI>?D?=(Mh(6Wm6=+O4l2~P(?kwjfhI$&e8$huH*~!F7nk<0%rrbTB4N(3}$qr$_G7$eAytiQN3n%"
        b"W(G%NWzd}!&k#*1jiU%>`fA~5xfl$%X0ooCeVub7iHi12HCkQ(t(AIs8xaID=~|EXSJpQr?)@*Buc&Hrl9oZJq"
        b"7ZwPlF@DM%&|A&u7@JOcIW5Z{muR7c@>w#C>$Wag>EkwVP$Uc-*C|Hd1S84Jx|?;E(9<ZXq_9cJtqfBM1t`-ho"
        b"sp9m$cjmiR)d%rD*o@P(^+VJ>716c5zsQLn?eA@x)y~aN+hAy<|b}iF|h$q``i}LE4<>kmOB*sUb)Loc#zRI2v"
        b"Oma)5Lb0&~xckiH`YAQY<n$Pv_n3??w0FqvEWGRGemjMJdS{Vf3@Ake=O_ZnGFJ`+QI!vFRh62WiIw?!Bd#pi`"
        b"eWP!uaBvge$CKq<!A|#24(76DE?gBqzG|Di{=^K84o?TiyOyqi?gaWzgEkfek?L9k-MGrGqU^)wYysTDaz(rKR"
        b"dF19`r1j7w!*Q{g%Pif5KC*%1gq&DS^2|*F2m08|$4hGx^28S3(UJ|NK}%U&Wt>Jz5ky5<6jq^?#1vRcSlS>*O"
        b"gxwL@;oHkAz6>#Lpe}cEQ-t(fs|O0eJ|P2W+7-upZ^X<^Jt}PL9pqhfyf}<{Ln9r#Bjq%gy@e-r9-pEkRG1v0A"
        b"=|X)NRm%`2*9+40o_I(Ll$S5VRMvt@(4$LHYXl266<(`ik~9D$bDNQ5EF#R<SN?P@hwM>gzY9FQgJ&ssg^qFlm"
        b"by((OVgj%hGiBE1Om9LQ1-sKYs$_8{j%@JJUb1K~#jmP8o9r|;i+5kM?R{C7z)iX;UeF(ZzX81OZKD=?-)Myt_"
        b"C&x%}u+(Xqb1(m$9@{6h!U>9E9RA*>}kqM+MAsU-=GPVp`=rh%50LJH!j;_rw$qQBr3Ze}st2NZlPXrBC9;I@d"
        b"QR|TcBqmbePqU!XQ!NOXg^=WDd@0gI!Aa{-8*Z867^$p?02pSa*&vOqLK|5`(=DJF3IGyRm1SL6F5v=GD1{4gm"
        b"PEaVD|imYN3@r7zRXl3fS8$yDU)Vsdp#Pq7o?k@0>BMapa3l(_9P-Ol)|M_q_h!Nqe2o4(cr6uuOp@!v1P&~%h"
        b"=srWu`R;GBmva5YSQ;tCe+%0c<m{%MA0(oam@S-V@}inrj%aV$fp7p}l5&2+|ov&vqJd)9ohQbS5P}?<LoI)-3"
        b"sqQ+YB{$Vi-A@Ys)VBU2wfCLUZgcKV3pr8(6N9W>jh-%&L)rFjLFkk&_3hP47)ax5V(?S7t0>{VK+1c2a&Oqbp"
        b"=gBL8@0t;g)bE#Evsh%q*(^FCE6DfmK3auhk1a<tP1g_6LnNv?d8ZH`%%F(c#dK#2dPu2oC(>f)iW$anK*n{b;"
        b"ZoAV&)1ZBtsifap*k};XbfH{B_aLZKr-IadO0I`B_>meH@0<$Sb3z0;r{We^#)3d)(D%G@1P4|=hJ>TceMhW>v"
        b"hv+|B*z3RN0f0QGO*^3Pgv<YnjU!f&eyX7iaLUobTtWhLd!HH;yT734x<KwKYT}IouNUuZRS<PWVu^}DN-_^V;"
        b"hoaR`+H(<T>1GV5o<&Hl%-0L`xhfggCyGk-t{yAT*1M_vS>&WM~9gizR(z1G{b7Izt2B5TNDDaElh_#nxuiHjC"
        b"^qB}3;j{lN(8RQ_S$|A58t!+VrrQM|XX@dFYhfY>79y(V;CIcrf(SG3Pl{NJYr-pUrQjPN(NzMBT}zBVkY8?i7"
        b"N(PNsYC-uPSHFj5h7=*3Y7=Wv1gpHt_pqJx_M~p0Jex4?=6Iva4!9}wB-wB@V#dHK0z21%#C+Q=0w*?KuApA&S"
        b"`K8bM^6sb<<y)`zn)Vy7L>AYD3chBFBY5k>*pyH+;H9q~@VWwCg6dU{)TB6U!ohq7a2dgtXg%nA(sUqu1|@_@0"
        b"`<^nICNdZbCX&nt@P0l7rubp(^6uoAu@@V`f%A~W_&J*Z=oH)Xt^&aBoIw#ngKluTas==gl!USXck1DRndbr8|"
        b"ZRHwDlHZ_f}%IH0lDSd^TQpe0F!}Vfk4v;Ysv+iGKe^iP=AQD~f5Q#j`b=k!nv>)U0z^Zq$yF#1Tb4b%?)N88M"
        b"i>NqO3;kg*V|8yfc($Np-a5m!QUb|cgxW4SPiEA|OrC*@M3qEb{Q@@H+7mnQgaqKw>LqLxI77~IbZ>P1=ZNywk"
        b"o#9Jcmdz#^sSc#&j8zO9Go@CA+xmkch2)&SqE3icX4@;9q1UR)8?ju|#1xQ}xM1)LodcbI~pyod!3l|?l-4P)^"
        b"E!A$6ha>_lMEJ;68<Y!$2q;hZu%fvFlZ6|4KnNVa=aQ+)qLrffM`6+9`}?{Ij8sFnts}&@doIZ$C$_FtFVJRcy"
        b"<2yO_}JP^t@$1NGL==;*LKwB3}_^(cT*%YjP25mVt$}()^yw1MF815O<ffoRGtF+hNHAkyE@<5QHUI`l?rw?B*"
        b"#fA=#mtzf6p6}gDFp`1*0d$;F#-5K2aq<@K5~@4!Z&pBh|X}e`cSPavU|fL0I%Bs?jWouJt@8&TO(N@FXXV@$*"
        b"WjUBO+m0HgftfE3E-OP>Yb9QdgbP*DWxNyVl}DH=wwB^tm#oL#ALKSr-%%+Lu<4q`z#G`l3FI--dZ%@|GErAAQ"
        b"Jp}TDJ!~Tp<56Gz!_q3J4p!I{%!(CrrL+dGIvkT2TH0js;7oCGbHQYMYIrSpfqGGpTIYtX1F>;YzE4PZO2bHR#"
        b"F)XsD28_u*v=0{>K`~HSYBmbCu4!}wyU#vzPipO|Pt!%2#8<+hR^Kc(2!K`x{eyH&Rli_-P_fCy83y$jI36RNg"
        b"Nm?b>vd=pkz*s+65S+cH6e2Z&T;NS)X2mtpg4QPU#BKcBBlP=e9;Y@-~13O^3+%1hbR1XOGw%_AVLvWDUV48aG"
        b"S&pf&SVeP@I+Zp<vgS6u>CTe5|7`)v5v*=f7?ch|^x|#Ftw2Xr>wS&@BsVl@O*vK^Yx4qh&@?h8pt~9W8f~C%!"
        b"J@Zdx@afypwTOm-nmj?wQ<#?B;Gk0X=ol4X$1B^6v3(D<@e#;@R$iUe;*B;{?k9XWf-oB61!cP<M$H&JpJu3J&"
        b"^HBN8hcabXr2prmD_n@4cx3MWyRV8?tYb1s1e_wVY&y}5{CWTr0C2g{pR)zTG3tY~x^CrkgoOmsZFHJWp57{dZ"
        b"JpB(ma=4J_F97_d2AJ0w1o%R9t6dW|=~S<3&HLn!Sj#kT`_{GiuTt0i#*n-kKVxVtd-$BC?L&rfFdWy12!8!-%"
        b"P7X}4d0oQ&E=Ou50D??4caNKdakNjzCDIG<Gm4DM?Ze+hyB@#_eMB?E#0gNgJy07MeS2weG<7~T(w=P@P%4SDj"
        b"^}_;b9fmA_bs7U?9zbSK-f3g|%N{^|}wC&$IzP7}Q=~fqKO0(lerMosT{`=}zJr=-Cz{cp%yl#WZ-E`Q#eelRB"
        b"N$>4;>#Qv-F<s5ft*-0dpk?x_~;ensu>Dn55xA-Q`Mg}aY{P2l>x`X2Lrr31_XXgj8!Z6E#zQ_qLYR-Qz6u;{#"
        b"#;=PgLx!VNfZiu0t_iY(&&sif2b-p{#>Hke;TmLdMK&K-8%N412s;GaHin>{blTPEzZpGoY3)-~{)$J%ix0`Sz"
        b"*nz{_zw`9rNn8g_jh`fT3<YbK%fSmp?Rko~l5FmtSMI5W+`H*YzgGFCU1AftUlksiLb;*+>j}?mo68;6>WC_Ln"
        b"B#`|YEx*j<Z?Tw+z(n5mFtpxlx`^%8C+>us-2m0xJ)`oC0#aX=!`yDCJVF=swf0t<I*?KbaCS<FCuhw&3WNBTV"
        b"#m|NvoA{7xx?Cwm+bN0Yn~>M=jtMzTsDeuBeago~Xd;UBd5DBLiDJQOkZtJ!;faa#E4o4o2%PF0IO~wC<-<&oj"
        b"TH9UyWy!yewGruUDcBnc_+$Uc!-)ybThFN6QPL+Y`e=7U4rQQy`ZmAfC+W?nic&%40W_*~qkDQJ6ctw(TEvq%i"
        b"3gPJ5A#Z?`}s;L&PjXG^$AyUShJFb=Rht*b_n*J2nn&j#vj8s?uLZubKMYV6`TX1Oy@tkKwC&T0;9w;>HW*My&"
        b"{YoQf7mIZY*4RVSr)gNMF6AU_b3;{Q50x?h`p9ZkMS>`Z*VKl=p><)lNurUd1GRJ4{ti9y`<i5$+el{S47+(U2"
        b"JLF5y?LG|m7jE<yVuQw9FnqY#$>dwE%X4nPb>XG?~EW{*fn%Ava<k{T%w0b=HU-}GxDm=d8Wwc#nSyKRG+<+J_"
        b"g(q&d{&>iB}Hd<Vm}dp0ru%NxK2Ml$#F#!ZYW}++Lt($}nh-IQDXpC0|dEoMe@|?X>BE-qleT2}#HEaq#LX*ir"
        b"y$9}I{e+6E{Wk1O$KK1n6@niy)63LOg~q0M}1#xg1+1c-*EP=$)}qdF%>p^eJv%>LDgN<?<82MVq7ZtjdaJ*Fq"
        b"~*NqnBi*7=&L8f4C@mRJsJTye49sdmiHGkzCT7+Dl_>$)AOWws#5jmjxsRBmZlGoZ6q`9+gQNEFe2lVDECh!%-"
        b"1COs3DSd>9Sc=BE>@X)ouKJY^_xqYmzI^@Su=!WEn|Df<Jdn#tha5kDRlbs6@#Q}qgfK5fK>oJ-dbr1X`b;7Md"
        b"lNUulkemad?)wW;{f^=E9c{uir!f>(BP_qk!AQ}?sGVJB%$4!^Ii4+^+OgiA*oT2O;w(EYif2#i+sG{@xbN})^"
        b"=nck+<$osW(cmtW$G=CzIv%cIFs_>wUrd_Xjj&6S<q>v~KX{b@7JEEZRm$Y8(#wA@wA0g`8LV6f4i*90yDy$K!"
        b"#8F@734>bv$8uIN0hFBMC47GJA}`A1CRBLSvZHL%vsPjlVJnd|1YBFS4v&$TYV8^-&O+sp0!NMsmmbxdp8qHMw"
        b"xwJ&X|k<~Yy8g{#q?k!DMXl<@bG0!&`Iw{?s+nxQ`&Z4iKuQ@r29>w*z#aDEjtEgoGV7HU#pVKS!0N=dEj`r6&"
        b"=KV=M8tcAzP5-+xcPFpA)1ds7E?Oslp40g000)&nl*dKQ-NN;_K1bc7Q^Z3$vS%besnguq?|3ke{v)-~s9zrKN"
        b"hh~69$5a3gq8olMd>el&T8q5Q~B>Qv+C2z_IFzKKg>ECV1tf}NaYco@=#TI@-W4~xAK%u{XbVb|DeOA<E1xG2i"
        b"1SNAlKf)s4U)qE6$lbkeItP>bc^?7jQyQlx&%tB0sAHf1ytFjmG%jK@^H2I&>Zn_<dLV=OKs<<lhS!Cy7@7lS5"
        b"B=E-oGMs?K-ac78JjV=Zbc$b=OWXBbx}tH+pDtp4C9wjLf#B-N?2mo1;)_u{wxqY&dnUp()YyXHx^G({%!u1*p"
        b"*Qi{#<Q62k#6&>Y&LU1Wp6(SCkl~x3fUw%+&OgPdV@)|weG2tiMxviBi!<vSNdM1=_9zUw*PZ=L`?V1vB%fX^`"
        b"M*$wGza=1Og<?4|w1!2HKKIM8{TNc>t8{UwIW6EfX*E{1fpkY8!^{Nf?36HVwa?f=*4b;V%<1gtjs}BG=K_!Z2"
        b"f}Elb+MCI1*WU>BkA~+sHe(dL5aWI5U6Bth6fFew3u5KJ8M7Vs@<BZ9WSRm{EU_JYGL0B|BZVUf?oSKd=x}r_$"
        b"#PgLIZ65@qW<C`JSug$MZwrkTdmvm`p_)>+sF<^eBsTs9$>yrxmSNSW#ORdLm<a&RAQsA4Jx{7s+y<nLL+@Ro+"
        b"jBRY2+cWm_NHwtQxuP}cb@&-SG_%Nc3ithx51-_&VgT^s~zMBeMAxMNv<Ejh=<vp7DEMOZ5t{c?HQne~@<8R%X"
        b"iY)h^#MNb+7gT1tEQmz2kingdV4zDjgtSYKLGo{+9B%f?Tu$17ziWWDD&=~A=Z~adDuPj5KZfkzIJkC<!il0=y"
        b"iSioU+u?8M#KTGJs3bb#d`@YSo%U$`q1UZjiBCGfXt}hfe>90yA5J^4!1OE4KWT7POL_Q%tD3z)6JW|4#zJLhA"
        b"auV10u!?~%CEQ3PZO&Ny>*OJ)F&CXcYDoI$`cv+o84KVd)R%39%gS`hBp@zCVWD2(b91#`AVQP!mzgCV@um!Q<"
        b"e@YV;;P|Pp#;r|M+5U4aOXq1Sn!8=COM7JXV{B_Hg=HI;j&2xO1TIDCc%f4Y&Wu!@*Y&lM(>!F)(JeB?1Lvzc+"
        b"DW+Atvlm6roSRrD=UUS~j=G$x>vGhS-7OQ5utKAWQe<aQyI@61fo?a{x$;!Xe;<0PzttR;$lcjo)(JPnUBdA&E"
        b"lF9SRBZ_lieGo2}~xqLw4CqDg6Cg~4KJIKx`wo5~b&cwIMaWfISbn1*V&-*Xn21lO"
    ),
    (5, 5, 0, 0, -1, 1): (
        b"c-n1O+in{-5amVW!}`H`=}W#v&P8(91@se?0j}M4*LGqXU|@hnfK7sI3e^7No-^c1N?JhXb!IrXGqYA&X=4{<a"
        b"N1!C$_3}RSvyznI)@)7&<x5w*{&l)xLK$W@Ux5SgsVWNK$f7oAa^?4;Py#%VAa=y4);nAqkcBLYawxMFFj=?5c"
        b"uG2=gHsc5Xf;e>HyNjms_1i@2HP!^w!wRwoxbAcW!S$xLsUjc^!|#0y)ev;>dfyQ16s?ds^yurNXT(HfS+Mi^@"
        b"SB6+86R2OPZU$xPS|`r3e?8}(?wFJ$^&Y@tP(TrWZN`CVyp=xe1%Ofb8O)Q?zB#*z#NfkzL#HRLz6nw0n0-SZx"
        b"@A(IQ?ppd)pTy4k}e%C(fY=RfhX(*4goTIq0qhG0QQ7(s6ycP07iDPtEUi6vgS*MR2r>WeH@VVS)@|G#7#79kZ"
        b"_+g6psk1yM3e%)(j+TgX!Vl3X3i=BujA`wiL|%DBr^Y3E$j6lMJNJHhvd>K!It696`oUP{BQnB_V_7pn8vWILY"
        b"cRDfiML>ZSRu0mSH&YwGLW1)Hpc$pnt9Wfx9-e6Vk<FwHg;`;(=Rnt-GhF=&jE4GaE&WBh=1=GtuM@L2T{)q+x"
        b"oexFX>1%bQSd#2b}?uL=0qn<G{xx@{aG@8`o0%R@b{aiLV!Gt*iZOAc^m+b=~toa3!+6aC(~{J5Lk5Kjx$SNK}"
        b"}?2)^Yordek@ipEpM?r-n=nia+-Xr5}w5!WQ_qi8ruK#PD&Iv9>6-L{cI>5~)Qcm%ieC+?{H&`C0u#Ds^Q^tdf"
        b"9EBbJQU4Li91%JX&p~thmt3srBany{RSlO|xK<dRol3Dkv*fYYOP9;ryU`6(SGf_RRl1^#11V%I^2?vo#!xqDn"
        b"V-e!*NqZ<nO81y=%|xV28DPo)-R~Lk@d)A{f_c2#Bm4!6J6RM-kHPdkvcdF{Ac1CPNstMNWpbWhlzcMp%Nmlkp"
        b"_sCh%q_)(cXcG`KUFRdCd!JIdaR2L86~0=PyG?0?eu4soD%e$kVcp?ejqfqz`rv9Z!#l-N7o5u7Byp@in3XMJ}"
        b"NMjD+s8`RH<c>f)sP18x4Yls*zZcq*B!PBh_Rvf}eKrlUmJ%XfXiz-6&B~#Jm1x=(*4s!l!NPvMER!^e{+j7Z$"
        b"~ha0yjYr?S1p_PH@HO{0zynah^T_9&;3s^&_YD=u!KaW7W&v0jQ1CSvnRiT}k`O%JA|M@E3YkZANX!I<?pi4$|"
        b"=U5=mj&vk+uIuqp&ZM-eUxTans%f%)E5h2nFi4#i_Eh$LuxE!2!`|5k?FL;cfZ1Ahwayjod?xHe~USy@x)xA)9"
        b"zuwfk57X`C21B<&0PQ6jiS43#8~u6h1|@TH_M4?${Nj%RCIkPtzMIpyo=b*&mrN+_%cfA97QL?`&DyQ1VQf)pZ"
        b"z%fPudn^$mH(;t=owG~pJ<<ns2AG>Y2)P{*f~t|k<1lSqV0Fq1&g4^88t@;0L0>GCQ^)8*u@yd$K!-jpG#ey3g"
        b"0mtrm0ke2yYt}c)~5Gsl2L$p~%l;!LQ_$92d{nC{c>iBY<aq??ramf_8*xLUZ<eC+bJ|5zjcYV`eVmsVL<Hj81"
        b"5Dzk0VSt~NWwJg(5-XL#Z}@Ierln4;Z`w1QAq8e+o%CtsSD34A$7HtS*Awgq|>Z~xm)pfDGINfyAx<4<)%0A%c"
        b"LhSXRfCC2317m8~p_+;;1C+>wIl;iouQc;Nyf|6n$lpZEPnz(CsdMd;6pc##-z{AM_fivvpC3<U3`pTK-j-G31"
        b"<b_WwdAG=Knj<ItC&X;e0z>14-SpD(*zw{KsWa5j7og@EA2#|0TINu)z`-mxTjj(CJgpAcPQ*6dmLfNz4jKw%<"
        b"@48c%(>aUt<&pG#k@@$vt#md!E}Znac_2S&Nefu5^DyD_iU7%@Jz>gGDy|wna}w*Ap<w2H}XmOBc`2vZy;Lo9k"
        b"D{Q-+H$%G*L39=MZN@3x{+3X6;Y;Su23Se;6mrW6_b789nK!Y}2>>ndg=FuMYCIu6zK4cITI;hv#cV3WqBv_>}"
        b"GaQa*8)%hT#_`Y3}L7M{)TZwl!A84sb`kA@?Vom=g_k;%IJkpx-Mi?Q&CJ8hNT(0~5|@%if}"
    ),
}


def verify_paths(covered, debug=False):
    """Complete the blocker tree enumeration by testing the first threshold crossing."""
    from functools import cache
    from math import isqrt
    from fractions import Fraction
    from collections import defaultdict
    from itertools import chain

    S = 1 << 22
    P = 4096

    @cache
    def trees(n):
        out = []

        def rec(v, lo, m):
            if m == 0:
                out.append(v)
                return
            for j in range(lo, m + 1):
                for t in trees(j):
                    if v and j == lo and t < v[-1]:
                        continue
                    rec(v + (t,), j, m - j)

        rec((), 1, n - 1)
        return tuple(sorted(out))

    def parents(T):
        p = [-1]

        def rec(t, i):
            for v in t:
                k = len(p)
                p.append(i)
                rec(v, k)

        rec(T, 0)
        return p

    def lab(p, j):
        dep = [0]
        for u in p[1:]:
            dep.append(dep[u] + 1)
        s = {0}
        while j:
            s.add(j)
            j = p[j]

        def tag(i):
            j = i
            while j not in s:
                j = p[j]
            return dep[j], dep[i] - dep[j]

        return tuple(sorted(map(tag, range(len(p)))))

    counts = (4, 9, 20, 48, 115, 286, 719, 1842)
    if tuple(len(trees(n)) for n in range(4, 12)) != counts:
        raise ArithmeticError("tree enumeration size")
    print("Rooted tree counts for 4 through 11 labels", counts)

    @cache
    def point(i):
        a = i if i <= P else 2 * P - i
        return ((P * P - a * a) * (1 if i <= P else -1), 2 * P * a, P * P + a * a)

    def low(L, z, x):
        (a, b, c), (d, e, f) = L
        if z * b >= x * a and z * e <= x * d:
            return -isqrt(z * z + x * x) - 1
        return min((z * a + x * b) // c, (z * d + x * e) // f)

    def high(L, z, x):
        return -low(L, -z, -x)

    def cheb(k, q):
        d = [Fraction(0), Fraction(1)]
        for j in range(1, k + 1):
            d.append(2 * q * d[-1] - d[-2])
        if not min(d[1 : k + 1]) > 0:
            raise ArithmeticError("bad angle")
        return d

    @cache
    def line(k, j):
        q = Fraction(j, 512)
        if not 0 < q <= 1:
            raise ArithmeticError("bad cosine")
        d = cheb(k, q)
        b = q ** (k - 1) / d[k]
        a = q**k - (d[k + 1] - q * d[k]) * b
        return int(a * S) + 2, int(b * S)

    @cache
    def first_q(k, m):
        # For q=j/m, use only values with a positive Chebyshev sequence up to k.
        for j in range(1, m + 1):
            a, b = 0, 1
            for _ in range(2, k + 1):
                a, b = b, 2 * j * b - m * m * a
                if b <= 0:
                    break
            else:
                return j
        raise ArithmeticError("empty angle range")

    @cache
    def normal(k, s):
        # Binary search near cos(arccos(s/4096)/k). Every returned line
        # is independently validated by the strict positivity check in cheb.
        low = first_q(k, 512)
        high = 512
        while low < high:
            m = (low + high) // 2
            a, b = 1, m
            for _ in range(2, k + 1):
                a, b = b, 2 * m * b - 512**2 * a
            if 4096 * b < s * 512**k:
                low = m + 1
            else:
                high = m
        return line(k, low)

    def upper(k, t, u):
        if k == 1:
            return max(0, u)
        if t <= 0:
            return 0
        u = min(t, max(-t, u))
        A, B = normal(k, (u * 4096 + t // 2) // t)
        return max(0, (A * t + B * u) // S + 1)

    @cache
    def green(k, j):
        q = Fraction(j, 256)
        d = cheb(k, q)

        def floor(x):
            return (x * S).__floor__()

        E = (floor(d[k - 1]), floor(2 / q**k), floor(-d[k + 1] / q ** (2 * k)))
        balls = []
        for i in range(1, k):
            balls.append(
                (
                    floor(q**i * d[k - i] / d[k]),
                    floor(q ** (i - k) * d[i] / d[k]),
                    1 + floor(q ** (2 * i) * d[i] * d[k - i] / d[k] ** 2),
                )
            )
        return E, balls

    @cache
    def nodes(k):
        return tuple(range(first_q(k, 256) + 1, 257, 5)) + (256,)

    def upper_quad(a, b, c, l, h):
        val = max(b * l * S + c * l * l, b * h * S + c * h * h)
        if c < 0 and 2 * c * l + b * S >= 0 >= 2 * c * h + b * S:
            val = b * b * S * S // (-4 * c)
        return a + val // (S * S) + 7

    class Bounds:
        def __init__(self, k, box, level):
            l, h, r, t = box
            self.k = k
            self.box = box
            self.ang = [point(l), point(h)]
            self.valid = True
            self.memo = {}
            self.rop = {}
            self.lens = [[] for _ in range(k + 1)]
            co = high(self.ang, S, 0)
            if upper(k, S, co) < r:
                self.valid = False
                return
            self.xhi = co * (t if co >= 0 else r) // S + 1
            self.rmax = [S] * (k + 1)
            self.rmax[k] = t
            for j in nodes(k):
                (a, b, c), balls = green(k, j)
                val = upper_quad(a, b * co // S + 1, c, r, t)
                if val < 0:
                    self.valid = False
                    return
                for i, (A, B, C) in enumerate(balls, 1):
                    R = isqrt(C * val) + 4
                    M = (
                        isqrt(
                            A * A
                            + 2 * A * B * self.xhi // S
                            + (B * t // S + 1) ** 2
                            + 2
                        )
                        + 1
                        + R
                    )
                    self.rmax[i] = min(self.rmax[i], M)
                    self.lens[i].append((A, B, R))
            if level < 3:
                for i in range(1, k):
                    self.lens[i] = (
                        sorted(self.lens[i], key=lambda v: v[2])[:4] + self.lens[i][-1:]
                    )

        def chain(self, z, x):
            rr = isqrt((z * z + x * x) * S * S) + 1
            hi = [S * z]
            lo = [S * z]
            k = self.k
            u = high(self.ang, z * S, x * S)
            v = low(self.ang, z * S, x * S)
            r, t = self.box[-2:]
            b = u * (t if u > 0 else r) // S + 1
            a = v * (r if v > 0 else t) // S
            for j in range(1, k):
                cap = upper(j + 1, rr, z * S)
                h = max(A * z + (B * a - R * rr) // S for A, B, R in self.lens[j])
                q = min(A * z + (B * b + R * rr) // S + 1 for A, B, R in self.lens[j])
                hi.append(min(q, cap))
                lo.append(h)
            hi.append(b)
            lo.append(a)
            return lo, hi, rr

        def vect(self, z, x):
            if (z, x) not in self.memo:
                self.memo[z, x] = self.chain(z, x)
            return self.memo[z, x]

        def values(self, z, x, labels):
            lo, hi, rr = self.vect(z, x)
            cache = self.rop.setdefault((z, x), {})

            def bound(i, j):
                if j == 0:
                    return hi[i]
                if (i, j) not in cache:
                    v = upper(j + i + 1, rr, hi[0])
                    if i:
                        v = min(v, upper(j + 1, rr * self.rmax[i] // S + 1, hi[i]))
                    cache[i, j] = v
                return cache[i, j]

            return {c: bound(*c) for c in labels}

        def lower(self, z, x):
            lo, hi, _ = self.vect(z, x)
            return lo + [-h // 3 for h in hi]

    def captest(B, groups, rays):
        labels = set(a for g in groups for a in g)
        for z, x in rays:
            m = max(B.lower(-z, -x))
            h = B.values(z, x, labels)

            def keep(g):
                a, b, c = sorted((h[i] for i in g))[-3:]
                return (a + 2 * b + 2 * c) * 3 >= 5 * m

            groups = [g for g in groups if keep(g)]
            if not groups:
                break
        return groups

    def value(u, v, a, b):
        C = u * b
        D = v * a
        return (C * C + C * D + D * D) * S**6 // ((a * b) ** 3)

    @cache
    def shorten(g):
        return tuple(
            sorted(
                a
                for a in set(g)
                if not any(
                    b != a and b[0] <= a[0] and sum(b) >= sum(a) and b[1] > 0 for b in g
                )
            )
        )

    @cache
    def rays(n, tilt):
        return tuple(
            (16 * (n - abs(i)) - tilt * i, 16 * i, 16 * (n - abs(i)))
            for i in range(-n, n + 1)
        )

    def test(B, groups, n, tilt):
        C = rays(n, tilt)
        last = None
        p = 0
        for z, x, u in C:
            lo = B.lower(z, x)
            if last is not None:
                v = min(
                    (
                        value(u, v, a, b) + 1
                        for a, b in zip(lo, last)
                        if a > 0 and b > 0
                    ),
                    default=None,
                )
                if v is None:
                    return groups
                p += v
            last = lo
            v = u
        gs = defaultdict(list)
        for g in groups:
            gs[shorten(g)].append(g)
        labels = set(a for g in gs for a in g)
        H = [B.values(-z, -x, labels) for z, x, _ in C]
        rem = []
        for sub, G in gs.items():
            m = [max(1, max(h[a] for a in sub)) for h in H]
            v = sum(value(r[2], s[2], a, b) for r, s, a, b in zip(C, C[1:], m, m[1:]))
            if v <= 8 * p:
                rem.extend(G)
        return rem

    # Initial centered bins
    main = [
        (-1, 0),
        (-4, -1),
        (-2, -1),
        (-1, -1),
        (-1, -2),
        (-1, -4),
        (0, -1),
        (1, -4),
        (1, -2),
        (1, -1),
        (-8, 1),
        (-4, 1),
        (-2, 1),
    ]
    more = [(-8, x) for x in range(-19, 21, 2)] + [(x, -8) for x in range(-6, 9, 2)]

    def initial(T):
        p = parents(T)
        d = [0]
        for a in p[1:]:
            d.append(d[a] + 1)
        e = sorted(upper(x + 1, S, -S) for x in d[1:])[::-1]
        return 6 * (e[0] + e[1]) + 3 * e[2] >= 5 * S

    @cache
    def gap(a, b, c, d):
        if a > d:
            a, b, c, d = c, d, a, b
        if b >= c:
            return S
        x, y, z = point(b)
        u, v, w = point(c)
        return (S * (x * u + y * v)) // (z * w) + 1

    @cache
    def reaches(r, box):
        a, b, c, d = box
        return 3 * upper(r + 1, d, d * gap(a, b, 2 * P, 2 * P) // S + 1) >= S

    start = (0, 2 * P, S // 3, S)

    def children(box):
        a, b, c, d = box
        if (b - a) * S > P * (d - c) * 3 // 2:
            m = (a + b) // 2
            return ((a, m, c, d), (m, b, c, d))
        m = (c + d) // 2
        return ((a, b, c, m), (a, b, m, d))

    class Crossing(Bounds):
        def __init__(self, k, b, cuts):
            l, h, r, t = b
            c = low((point(l), point(h)), S, 0)
            self.valid = False
            if c * (r if c > 0 else t) > cuts[k] * S:
                return
            if c > 0:
                t = min(t, cuts[k] * S // c + 1)
            t = min(t, upper(k, S, high((point(l), point(h)), S, 0)))
            if t < r:
                return
            super().__init__(k, (l, h, r, t), 1)
            if not self.valid:
                return
            self.slow = max(0, low(self.ang, 0, S))
            self.shigh = high(self.ang, 0, S)
            self.r = r
            self.I = [
                (i, k - i, self.rmax[i], cuts[i], isqrt(S * S - cuts[i] ** 2) + 1)
                for i in range(1, k)
            ]
            for z, x in [(1, 0), (0, 1)]:
                lo, hi, _ = self.vect(z, x)
                if any(a > b for a, b in zip(lo, hi)):
                    self.valid = False
                    return

        def chain(self, z, x):
            lo, hi, rr = super().chain(z, x)
            g = low(self.ang, -abs(x) * S, (z if x >= 0 else -z) * S)
            for i, h, m, u, t in self.I:
                y = min(t, m) * abs(x)
                lo[i] = max(lo[i], min(z * u, z * m) - y)
                hi[i] = min(hi[i], max(z * u, z * m) + y)
                N = min(g * u, g * m) + (h * self.r - (h - 1) * m) * abs(x) * S
                if N > 0 or self.slow or (N == 0 and x == 0):
                    w = N // (self.shigh if N >= 0 else self.slow)
                    if x >= 0:
                        lo[i] = max(lo[i], w)
                    else:
                        hi[i] = min(hi[i], -w)
            return lo, hi, rr

    def improve(H, E, n):
        ii = [i for i in range(2 * n + 1) if E[i] < H[i]]
        if len(ii) <= 1:
            return 0
        start = max(0, ii[0] - 1)
        end = min(2 * n, ii[-1] + 1)
        best = None

        def cross(i, j):
            return (n - abs(i - n)) * (j - n) - (i - n) * (n - abs(j - n))

        for i in range(ii[0], ii[-1] + 1):
            # Only constraints at potentially improved directions matter.
            Y = H.copy()
            for j in ii:
                if i == j:
                    continue
                k = i + 1 if j > i else i - 1
                sgn = 1 if j > i else -1
                b = (sgn * (H[i] * cross(j, k) + H[k] * cross(i, j)) + n - 1) // n
                Y[j] = max(E[j], min(Y[j], b))
            t = 0
            for j in range(start, end):
                if H[j] == Y[j] and H[j + 1] == Y[j + 1]:
                    continue
                u, v = (n - abs(j - n)) * 16, (n - abs(j + 1 - n)) * 16
                val = value(u, v, Y[j], Y[j + 1]) - value(u, v, H[j], H[j + 1]) - 1
                t += max(0, val)
            if best is None or t < best:
                best = t
        return best

    @cache
    def arcs(i, c):
        ans = []
        for a in range(0, P, P // 80):
            b = min(P, a + P // 80)
            L = (point(a), point(b))
            z = high(L, S, 0)
            m = min(S, upper(i, S, z))
            if m * z < c * S:
                continue
            ans.append((m, L))
        return ans

    @cache
    def off(i, j, c, z, x):
        norm = isqrt((z * z + x * x) * S * S) + 1
        return max(
            (
                upper(j + 1, norm, high(L, z * S, abs(x) * S)) * m // S + 1
                for m, L in arcs(i, c)
            ),
            default=0,
        )

    class Grouped(Crossing):
        def __init__(self, k, b, cut):
            self.cut = cut
            super().__init__(k, b, cut)

        def values(self, z, x, labels):
            h = super().values(z, x, labels)
            for i, j in labels:
                if 0 < i < self.k and j > 0:
                    h[i, j] = min(h[i, j], off(i, j, self.cut[i], z, x))
            return h

    def tailcap(B, groups):
        k = B.k
        r, t = B.box[2:]
        c = low(B.ang, S, 0)
        L = max(S, c * S // t)
        hi = {}
        for i, j in set(chain.from_iterable(groups)):
            if i == k:
                v = upper(j + 1, S, -S)
            else:
                h = k - i
                m = B.rmax[i]
                u = (h - 1) * m - h * r if i else -c
                v = min(upper(j + 1, m, u), upper(i + j + 1, S, -c))
                v = v * S // r + 1
            hi[i, j] = v

        def keep(g):
            a, b, c = sorted(hi[p] for p in g)[-3:]
            return 3 * (a + 2 * b + 2 * c) >= 5 * L

        return [g for g in groups if keep(g)]

    def strong(B, G, n, tilt):
        C = rays(n, tilt)
        last = None
        p = 0
        H = []
        qs = shorten(G)
        rm = {
            q: shorten(G[: G.index(q)] + G[G.index(q) + 1 :])
            for q in qs
            if q[1] > 0 and G.count(q) == 1
        }
        need = tuple(set(qs).union(*rm.values()))
        E = {q: [] for q in rm}
        for z, x, u in C:
            lo = B.lower(z, x)
            if last is not None:
                best = min(
                    (
                        value(u, v, a, b) + 1
                        for a, b in zip(lo, last)
                        if a > 0 and b > 0
                    ),
                    default=None,
                )
                if best is None:
                    return False
                p += best
            last = lo
            v = u
            h = B.values(-z, -x, need)
            M = max(1, max(h[a] for a in qs))
            H.append(M)
            for q, g in rm.items():
                E[q].append(min(M, max(1, max(h[a] for a in g))))
        v = sum(value(r[2], s[2], a, b) for r, s, a, b in zip(C, C[1:], H, H[1:]))
        if v > 8 * p:
            return True
        if v < 6 * p:
            return False
        return v + sum(improve(H, e, n) for e in E.values()) > 8 * p

    def thresholds(m, multiplicity):
        if m == 10:
            nums = (18, 6, 2, 13, 15, 15, 15, 15, 15)
        elif m == 9:
            nums = (24, 34, 60, 73, 100)
        elif m == 8:
            nums = (43, 56, 100)
        elif m == 7 and multiplicity >= 3:
            nums = (44, 75, 100)
        elif m == 7:
            nums = (44, 100)
        else:
            nums = (100,)
        return tuple(S * u // 100 for u in (100, 10) + nums)

    def collect():
        groups = defaultdict(dict)
        survivors = 0
        for n in range(4, 12):
            cases = trees(n)
            if debug:
                print("trees", n, len(cases), flush=True)
            for t in cases:
                p = parents(t)
                if not initial(t) or covered(p):
                    continue
                survivors += 1
                paths = [[]]
                for j, u in enumerate(p[1:], 1):
                    paths.append(paths[u] + [j])
                heights = list(map(len, paths))
                m = max(heights)
                cuts = thresholds(m, heights.count(m))
                for path in paths:
                    d = len(path)
                    if 3 * upper(d + 1, S, -S) < S:
                        continue
                    if d < 4:
                        raise ArithmeticError("short mark")
                    if len(cuts) <= d and cuts[-1] < S:
                        raise ArithmeticError("insufficient thresholds")
                    for k, v in enumerate(path, 1):
                        if 2 <= k < len(cuts):
                            g = lab(p, v)
                            row = groups[m, k, cuts]
                            row[g] = max(d, row.get(g, 0))
        print(
            "Through 11, residual trees, profiles and groups",
            survivors,
            sum(map(len, groups.values())),
            len(groups),
        )
        return groups

    TESTS = [("main", 0, 0), ("more", 0, 0)]
    TESTS += [
        ("test", *p)
        for p in [
            (8, 7),
            (10, 3),
            (10, 11),
            (14, 5),
            (14, 9),
            (14, 15),
            (10, 9),
            (12, 15),
            (16, 5),
            (18, 12),
            (26, 10),
            (26, 13),
            (26, 17),
        ]
    ]
    TESTS += [
        ("strong", *p)
        for p in [
            (14, 4),
            (21, 4),
            (24, 5),
            (32, 4),
            (14, 9),
            (14, 14),
            (20, 11),
            (20, 17),
        ]
    ]

    def apply(B, groups, j):
        kind, n, t = TESTS[j]
        if kind == "main":
            return captest(B, groups, main)
        if kind == "more":
            return captest(B, groups, more)
        if kind == "test":
            return test(B, groups, n, t)
        return [g for g in groups if not strong(B, g, n, t)]

    import base64, zlib

    raw = zlib.decompress(
        base64.b85decode(
            b"c-qZf+i~nT4kfkhUAk7Y%MS;@j~l>*pbrPoAxsDp0z=>HR*Q|t0Z7Tdv(we(Qd1NKzJP-RNDjgL#1PWsARPyR{}knc"
            b"l>3!uT1bZsGnZJm(2^vhv(_otcs|*9@5rQhiF7>haoCUdpKqk(zmJ38LRfkI^(fg7^5aWCH`3sZND?2d?FTEDbH7Vc"
            b"ZKk6<_rmrp%*VLVQ=i|T$Bq5$?PT@cTN5pa<7XpBYbi`spoP!zX{0d3EUF#liOrAr8-sT?sTqbB&Tqj)R@qaq?DUSx"
            b"L;I-DK151bRKH)k=3@7H8SV9Dq)YZX%WGQc__tus$V^B4nT_r|`cn++`<2sYH=Cogsr=S0*n;_P`4?5bs0Qh+=f}hn"
            b"tPe=s6@@WAdVZ<3StfSb!VhTU3tfc#cv0iCj0W72VX-e+_%?B-Chl9_7$PE7<9d%s_I8+t|8hehtWPgri7lWCzgN}@"
            b"pVb#vHMzB+>P~X%;g*j<*+-x`jaw^iW2p-`-Er^c>_!vg*2wo5Mj|8^TTH9b(|&oM0)4wofKcWY*bD|{(_OV`8%?RY"
            b"9R=m+^Px7=qaBT{K?g8)Sc33cyksLT$)hS~SoxUf6>j`vaw*njbsE<R>a%jhl?ZZ!m+WGEf<TG}#V&3H9`iy4SK>=i"
            b"HXo|#=>R%B(LL4B-HrY3K&f@SVwVv{TKHdRZk|8cxPA4e>b@-?qoxHDXJLiOYJP=RVGVlKSvLBD@T@QyU8sB?ePQYY"
            b"0SrQNAzm{2CE&!8<lI?(pBc0;F}c=4)#JPvKToY9r}4#Ja&h9maeBR3v!*A@D#s4a1Rt}Ez~|z^a>oTr1^`aR*#)_N"
            b"z3>pDY5ru9TZt&%VdedsI2=OWM|=vyjT)zD;&9t0j4tNayr)}|>1ezfu~ZNmE~jzOhZW&@O2w??lJ&tO^=304%xLp("
            b"VMGSPnhr7Ox08v4P77K6%yVSpusaq3n0S5Y;SYHbcvVzB;a+lkd?{j&gd3#n<&6-AdsCUrEL{~{7_nLcUpaIZ1WCA~"
            b"LAoVxoZ$Eu>2D;yXXXR=8>c`M;zjBBQ!x^k1Y^sF3v1w)&=Ds6>d^PIaw9WHD9YDe6eLzim;>6Qk!q9DnjH{lv(gFq"
            b";Ga7MEjZ!+=@fyO{b0;~Qs3bxa>+CAi||GPt86#Bh*{&>GplLU3pm&}5{0lDls3ENK`mxEn2jB11tO^UWQ&v(36O2o"
            b"C!zz13&47DNZ7Z3B3mON%0h3zB({m#o_c>hw@FiE$l*V#@rh^r$|(HGM67CROpM;;zU6D+$fwCZ?w?9<PUWErih?Rr"
            b"2oV^RCR@{9HY}eY%tbWeEW5tg%n1NdRjR%h!ml>@S;5MWl}J^gt#4}F_%s2^;y9QHuRs>jf|@ff{9??)DZEOxZ>**-"
            b"zn_Y1tl&V6dAtRzy{2QNnl^;~4kXYPv`T$nI2!c6SY~i(>3up)UA9nhh!`yr;9*4rZAPsBCDQQFCIt`O0NrdDoKO%s"
            b"5#}WE$a_)_r^dici&|zvbLr|-GEn*uq9heZJe9^^Re*zUt&-nVoquz*oDIAYQ0yiv=Lkc0PI+Y*h)0C*e~2SVk^joU"
            b"e6V9o-6z$!XhrZo2Px93aUCW3DSAI_0X^soNmw7RSv4#mO`>Nk2(v=F#-U5*Vk8cJk^*}#$kYz>)o~ZMZmA(m6-YVJ"
            b"QGMTu0T~7gvx;-v<}T4=PQziVnknIMWqwIlJGlX<)>}(WVq+G$uyKCkA(GBq38Ys^BtpXMhFv@=;o5}{X84AI?LN!o"
            b"xX&Q9-9L`ykyx~aSuUpqb7^TqMsD$g*tH)ajFVNG45TJ}RdkxFYOJ)UV9WDb$f<EljT{O|U@ALhREQP&`_C2f3IZlR"
            b"O>Xz&3#qb|7AeX~FjhGFtcYVwgsTYz00=7?k>P`QXeMiJFWik|Bw9LhTPY06itNrzmR&fq?7}F^F4<XjN%3ir3eYx@"
            b"X4A1G2f3bAvfMCb&S)VS44BZsIlxA6^qdWK8zu~>`0OA$&-RPc+Q>V=fvTQDlL*3zHbtp}?5n{muJ$RhV00Zu;x&{R"
            b"0@HZldeCenkAvg69xjYQS_Ss6lR4>fLi51UcA~U+m7*~8w}pq?DE!wOj|edMU0%+NkCK0|i@8JHxS=^W4t~BOv7{|9"
            b"Gu;TB9<AZ3IJX>lYmgm6H+nUq&pwV*lMJ40N&&E>Siu?$Pq|?u3)yeW8O*ll7>vvxjp6t5)sBovbaB*YlyAT(Mjca8"
            b"5S0QWWBbn+P&dZMgwrG5V1?S1N@bDT0edt~pi0Iohp{aR7aP=^(M%w3fI>ISYdoc6xy1=eCy4m|bYfvs)f9!E#J(Qj"
            b"2b>i)(OIs|PGFKzYi)+%yl9&e&ceFJHeWV>@x|LuSC+cPm8VLd<4IE=I+jKaUfn-dQB-^C|2S4(X#BJZ{)NI<BN8Ee"
            b"Z8X0M#xxi>GvLI_(Wa62=L$J2Z>-8vQ@dRI<)7toI~v>`-=OGdVb*Emz+PxD&{$jsSQDu{S#YF6PM(;LA0d1MNi%}X"
            b"-ovW)z3_2dxR-C_yI<9hH%-?Q`&bEU@$=x1$H5<u#`g-_(S9X^yz%xoGTOS1n4n%wv=fe!f=YxEpcfX75Z-~VSibfI"
            b"3TH~1U~-t%uH4!ZJvQMfD10k#L@Xw2nP^K&A=bzIa-1CZl70IGGC}+08v-Yr!P<$r+e<11a!vDWY%x>4@z^YJ-xP`9"
            b"qDnUMk1h{kQ#W8BdS70vh^|<TGk-kq%W-~)g>#AZxVy-o6s;9IP*v4_scwqejpw$(1g(IAh8ZDhhr~!KOHD-mQjm3$"
            b"ot~FaJTci>H&))@WMDBW+EXX;y>UJ>phUi?68YW;r@C@(N>EigkuM=Hk3V_D<~Ndu=mNQWRKqLs%5=7vnEk8*e97Rr"
            b"tc4Nmz;qJn#K=|xcWe~VpUJp;JGkqajJrMpYml_9o~&>toGqyJnT)$&@Y3+(q`(Cg<PAnHA51Vv_JqO=H$Q<bxCw0j"
            b"0-H==n@TrT8DGNOh{)rRVofOfG$BBh5O<_01prE$m$m_)avu+ifqr$NDf993ox@s2lr>YgQ}N2k1ndVC>=h2A_p`-F"
            b">ULJOpEoNW4xdTL@%K(ZHqmJ$Oj|m5Dk97f&b%!|OG0y05{k1>xRrR?LlVv)EkSf^Km;tS))@R_ULgti*8RAF{GY^g"
            b"Bofc6(!(40+0__<mE#;{d=<9|O*2guPWq`~vXAJl{5cN42brj>v$pEcY&Dc|*QR!jHE1i(NfWb>)RP*)4pj?J>894a"
            b"o|paePZT@uk;I#kD<v8fpica>>cE;Sic0G&qh7v-S5i|?0{MAR8rbz(_{i1QY9OM(-#jpU9f5-+b&ssdYrsivAjygZ"
            b"Da2S6^0OSnA_}{5_`QX@x+BaMOVm{H`h^tINYj09oYU7wNxXY;)fX304ma>;3*EOZ#LwLjM7e`NgSf95zuOL8rEq@Z"
            b"V-$RWAseBcKn^F@VCDF^ab>kBB=b|t{YhQ#Mk%HTeepSBQLuk|`>(?G>go1qb3b)I8tk7xk5RpUe&aFDpX1qEyT9lK"
            b"9N2xx!-$moey_tbD90stb!|DS6>_Q{7hb<#{*dkGSy@>O3;lc?eTU(>&rxmr@WvpAcklQ<M2uRYb?$5=m+<QTvLV4V"
            b"ZMZ4wW;1Wc3WrVI(SVds!Ip=>&jUwbQs-3}HoiS(xo@{S!L)n>K1=Qoq@8R#3;X_Yw44kpU)qbp4Sa?7<=vH7-x|*Y"
            b"z7a&&<&GG_yB9JGfv=o?`DQHjA_F~xeX;Smv+8eT)0M~e*~mdS>TH17V~upNH{P$p=T}env+$+Cy3&YD!?UM*mSS}L"
            b"j=1i-8(QKMy5I?IflMf92c9atuygpj@<t*c*7WUl$k08N+dEq9cN8DA<cAAY3%{YM+*#araBJ`|Q750NX+D-#v|zSo"
            b"s*6o82joaPAkgw#EvGLToYf2NHimWksX~COKHIUxs-De+_)x>JqG4N;gGOPM2pK?6=N<V+Y4oMla==f@ShS(@ev?2F"
            b"VsD(pjz=PHJSJr_DR)IqR#fl0jK;ez-xU8W)>!6Fbha6C_;8K(4m$lFr!ztm&j?MUN8R-$LY@^pWcrQ@gBS<0CN<@r"
            b"jAvI9B1oaXJegybT^5>7B_y9Sa+$>wyJ7B$tzf^>0l&tfnNN;bn`?Cmx~yJsq4zJHj$%wlvS;6#yL9sPzfjM-6Vmvd"
            b"SOh0_R(RtdhcPM!&-1iy$0F}tlZE^ii9B7Hnv@xm&(yZU7AS9DIJhdLv+umM=h?^H^&6$e80L>7)j{M=6ooF5x@qs!"
            b"JGosUe&Pqe<egh^ahEO?y!&8xjNXLn@Z>P!?8KTQZ+|raLsD<Wv7XmRwrw58I|6!5O;YicG!YjN<?o|$n}h-5PK_dr"
            b"<ydBgY<!v|(^oHDhwo%9C9+BdE=o2ap<$88Bj$@8PY(n+P`{;vx_^+BuyTECJ-?%or!a-L;|*LrBAgWSFKo>lf&|HU"
            b"-AXWC?hz&ymCtDh`|)HesGSVcoZaYcfEgM_B-h!SVIoF3tma3)EMLZn+}*wwx$}2uvX!tkr-5gZbPqET(4KgNE~<SL"
            b"`BiCp$-!5s>o;6Q^*ZlF1aQ>XZEl@MUNb6zZxb)|(pe(FN1Ay<wskFg_z9+C5b(>oI?CO!peNgqdA2o-*^Nw^;b>S-"
            b"dPTQE=h_Rm3!|5OL;oX+DacY6ocd1~U{3Qy_Rp}|Tsv0;8@)6u*;xX~US{c7|6n3Ae#>&O)jjBJe(fN$Be0L8P&AnM"
            b"{-x4B|GLZRrMdjvtJjK+;mo`LM{nqlL1|>Jtm052XSdF5aH$?MKX%?|VlPN>x!Kxug991-#<h;kBW0WCYU&r9gdnq8"
            b"GD>p}C?9P<&g%UHu*=qch1k^{@Tz)LZP}>URo#oqpQm=y>vp}_Y`1xoXQY=Vw(Y4+5#eUPxSPIj3q;gT{JzG&SKz7P"
            b"%7(eo=xBIH=V{ujw#Mo^Rh0v*;xtvkI*(lPh#Gg^c^2&d+u$tJX#c+m8;wsji)UOd;43=cnbVm?5>BeAI;~Nwacw^!"
            b";cj3QHhvIzA_J|qO$c0-j@=K+MCGC?Z|Yj7kK#aFSio!PXSDZO7vr)obIn~cqjz6cqyx?TeSSm?Q?Ax8_h|lZ?iF(X"
            b"nZGlkovxd+Q#g6vK7OA~1n9J)S8c&dECoBGV_}7DP9JL38dUC>rG&+?)8&~_{R`$|JL%*2w|1s!X3%`|=g*5Uloi#f"
            b"qZxs2l(=KIZMR-v&~R^O7MnFJR{M1{!WtoL=STQd<38#Th0Z1|>UMAvt*u(sRn89GromDrp<Q}ym%+l5Vqoi~rQ-D0"
            b"(pS1iy6=`G;_h`+IoqO=S=a&}&uR?XcI-Ye3q?6iqCDH6zE2;KEgx{y@af_;-tXJV@cDm>H^i$JKY0;-*&v64qGWM#"
            b"&<1_o8aj9Mt>^GYm(iEsuWOt`#twCa1j3LjgT%!)!dg(N`e<YuH9NH6mPV}#dpPVX^i1_xBEQKQI9)i!!9L2DAPb{q"
            b"R?4Gd2LEo?p?WSbMdMf1I<TrLQ=(zjb_u9#c7@^EsHoc68_n4C%@~AvFQXdfY#yNvkwY;m7aQAboDs5YG+(alK(Ii("
            b"g=NSTIi0Nr&V(>q0~H8R3jiAnziGDQgl&q&S<zf{!KxfOcC*6R<HaX4)qLe3o7$m~-1SAP8mua!IuK|5Xv_TnSD$3R"
            b"=R*<~upA}LoG`~Z6fws=I_g>{x16F5qRljZ4=-_s^M|j_1*GU1As4Z*=RlzOe?jw8ypf@dL;vCot*sLX&p9l<Hz7uN"
            b"a_ya6vEu|JdvQAd=loiPG=4iBca?39r-EhIoQ_|&h4WV_ci)RV$D^L=!nX|CHBL2q>O!sgh}6iG&9b((RXE$`bc3Ej"
            b"&&q6}L2xCB;bfBGWCqu@gpDC2xSk1_e`PF8ZM_u!W<fezd8SjbwyT%?6+q}$-{o@SU*X4w^O(O7eyVo(W*Cxyk+PXf"
            b"zS6$M9@IJC{P2;NZ&^HHF4b@tZ7e6m$aBPIC%YJE4|9>YD)UdCe(rQqii^_Y45$uvO0Z>d;-$C#&)bfR?y4&=_>?n5"
            b";)PiG1!z~0TKa3$Y$1h(yPtZA7S%{GR=y=tnNzdyY*m7FWd+43=xkL__iFa<tOl!Y>UA-GPU`2P=(2*k?8r<5k%heC"
            b"tALmK4|c>x6k1V*MOpzs9&X?bGz;3K3)X?o7H7V@1H$8k)(WF+>NA(bIW`h>A-Y|NC!@ggYTt5Xz(J-5U!r$x`(pjK"
            b"a`eP9+n#`rN#a^VXU2($)qEWM!b}Z$;2EdbA^mhTcBX4_lrZ4YcUM{TnI|X%|33-vpDNIrkfjqpM^1XQbp!YtZTuEy"
            b"b9$qm#0c+B7k{=OnI|nwKA{_DNX$Y)CZeD5BsqLa-^#(4qQa3J?2FNpbk+lOL(V4}&lLOZc`GoE7P+dd?xMJE%eIEO"
            b"p_ni+-g>@}X+OP$VsKxD5bV4KS6fHp(SaFV5e*0tyhV;!$6#s_t55#}y};uj"
        )
    )
    data = (int.from_bytes(raw[i : i + 3], "little") for i in range(0, len(raw), 3))

    def certify(m, k, cuts, row):
        def rec(box, d, groups):
            groups = [g for g in groups if reaches(row[g] - k, box)]
            if not groups:
                return
            B = Grouped(k, box, cuts)
            if not B.valid:
                return
            groups = tailcap(B, groups)
            if not groups:
                return

            mask = next(data)
            for j in range(len(TESTS)):
                if mask >> j & 1:
                    groups = apply(B, groups, j)
                    if not groups:
                        break

            if not groups:
                return
            if d >= 21:
                raise ArithmeticError(("unresolved", m, k, box, groups))
            for child in children(box):
                rec(child, d + 1, groups)

        rec(start, 0, list(row))

    for (m, k, cuts), row in sorted(collect().items()):
        if debug:
            import time

            st = time.time()
        certify(m, k, cuts, row)
        if debug:
            print("proved", m, k, len(row), round(time.time() - st, 2), flush=True)
    if next(data, None) is not None:
        raise ArithmeticError("unused tree instructions")


@cache
def suffixX(n, z, r):
    if n >= 0:
        return free_suffix(n, z, r)
    g = isqrt(r * r - z * z) + 1
    if n == -1:
        return (max(100 * z, 127 * z) + 74 * g + 99) // 100
    if n == -2:
        return (max(100 * z, 145 * z) + 120 * g + 99) // 100
    if n == -3:
        d = max(100 * z, 127 * z) + 74 * g
        return (max(2 * d, 147 * r + d) + 199) // 200
    if n == -4:
        d = max(100 * z, 127 * z) + 109 * g
        return (
            max(0, 2000 * d, 127 * (1153 * r + 1000 * z + 580 * g)) + 199999
        ) // 200000
    if n == -5:
        d = max(100 * z, 108 * z) + 76 * g
        return (max(0, 2 * d, 125 * r + d) + 199) // 200
    if n == -6:
        d = max(100 * z, 130 * z) + 83 * g
        return (
            max(0, 1000 * d, 65 * (1184 * r + 1000 * z + 632 * g)) + 99999
        ) // 100000
    raise ArithmeticError("bad support")


def supportX(A, B, kind):
    for x, y in kind:
        z = -S
        x *= S // 8
        y *= S // 8
        r = isqrt(z * z + x * x + y * y) + 1
        F = A.bounds(z, x, y, r, True)
        G = B.bounds(z, -x, y, r, True)
        h = sorted(F[2:] + G[2:] + (suffixX(A.extra, z, r),) * 3)[-8:]
        l = max(S, -F[2], -G[2])
        if 6 * (h[7] + h[6]) + 3 * h[5] < 5 * l:
            return True
    return False


def testX(A, B, d, n=12, tilt=0):
    H = []
    F = []
    G = []
    prev = None
    p = 0
    for z, x, y, r, h in rays(n, tilt, d):
        P = A.bounds(-z, -x, -y, r, True)
        Q = B.bounds(-z, x, -y, r, True)
        L = (
            (z,)
            + A.bounds(z, x, y, r)
            + B.bounds(z, -x, y, r)
            + (-z // 3, P[0] // 3, P[1] // 3, Q[0] // 3, Q[1] // 3)
        )
        if prev:
            v = min(
                (value(u, h, a, b) + 1 for a, b in zip(prev, L) if min(a, b) > 0),
                default=None,
            )
            if v is None:
                return False
            p += v
        prev = L
        u = h
        R = max(1, -z, P[2], P[4], Q[2], Q[4], suffixX(A.extra, -z, r))
        F.append(max(R, P[3]))
        G.append(max(R, Q[3]))
        H.append(max(F[-1], G[-1]))
    v = sum(
        value((n - abs(i - n)) * S, (n - abs(i - n + 1)) * S, H[i], H[i + 1])
        for i in range(2 * n)
    )
    if v > 8 * p:
        return True
    if v < 6 * p:
        return False
    return v + improve(H, F, n) + improve(H, G, n) > 8 * p


@cache
def limit12(b, cut, k):
    i, h = b[0]
    t = (point(i), point(h))
    u = min(S * b[2][1] // (2 * P), free_suffix(k - 1, high(t, S, 0), S))
    if i > cut:
        c, s, r = point(cut)
        v = (high(t, c * S, s * S) + r - 1) // r
        if high(t, S, 0) <= low((double(cut),) * 2, S, 0):
            v = v * free_suffix(k - 2, c * S // r + 1, S) // S + 1
        u = min(u, v)
    return u


def drop12(m, b, prev, k):
    if not prev:
        return skip(m, b)
    return b[1][0] + b[3][0] >= 2 * P or limit12(b, prev, k) < S * b[2][0] // (2 * P)


def check12(m, b, idx, prev, k):
    m, j, first, second, e, shared = m
    t, u, r, s, q = [(point(i), point(l)) for i, l in b]
    i, l = b[-1]
    first_arm = third if prev else arm
    if prev:
        r = (S * b[2][0] // (2 * P), limit12(b, prev, k))
        m = m - k + 3
    if 0 <= idx < len(DIR11):
        A = first_arm(t, r, q, m, first, e)
        B = arm(u, s, q, j, second, e)
        if e == 4:
            x, y = DIR11[idx]
            x *= S // 8
            y *= S // 8
            w = isqrt(S * S + x * x + y * y) + 1
            F = A.bounds(-S, x, y, w, True)
            G = B.bounds(-S, -x, y, w, True)
            h = sorted(F[2:] + G[2:] + tuple(free_suffix(u, -S, w) for u in (2, 3, 4)))
            return 6 * (h[-1] + h[-2]) + 3 * h[-3] < 5 * max(S, -F[2], -G[2])
        return supportX(A, B, [DIR11[idx]])
    ref, tilt, which, n = SECT11[idx - len(DIR11)]
    d = (8 * (i + l) + P // 2) // P
    dd = [d, 0, d + d // 2, 2, d + 1][which]
    if ref:
        zero = (point(0), point(0))
        opp = (double(i), double(l))
        A = first_arm(t, r, zero if ref > 0 else opp, m, first, e)
        B = arm(u, s, opp if ref > 0 else zero, j, second, e)
    else:
        A = first_arm(t, r, q, m, first, e)
        B = arm(u, s, q, j, second, e)
    return testX(A, B, dd, n=n, tilt=tilt)


def replay12(m, start, prev, k, data):
    def rec(b):
        if drop12(m, b, prev, k):
            return
        x = next(data)
        if x < 5:
            for child in children(b, x):
                rec(child)
        elif not check12(m, b, x - 5, prev, k):
            raise ArithmeticError("unproved branch")

    rec(((start, 2 * P),) + BOX[1:])
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


@cache
def radius12(k, d, w, z, r):
    if k == 0:
        return free_suffix(d, z, r)
    f = min(r, high((point(0), point(w)), z, isqrt(r * r - z * z) + 1))
    if d == k:
        return max(0, f)
    return min(free_suffix(d, z, r), free_suffix(d - k, f, r))


class Gap12:
    def __init__(self, key):
        self.key = key

    def bounds(self, z, x, y, r, full=False):
        if not full:
            return 0, 0
        q = []
        for k, d, w, s in self.key:
            q.extend([radius12(k, d, w, z, r)] * s)
            if s < 3:
                q.extend([radius12(k, d - 1, w, z, r)] * (3 - s))
        return (0, 0, 0) + tuple(sorted(q, reverse=True)[:3])


def replay_gap12(spec, data):
    m, k, mult, start, end, res, extra = spec
    B = Gap12(res)

    def rec(b):
        t = tuple(point(i) for i in b[0])
        r, R = b[2]
        if k == 2:
            if b[0][0] + r >= 2 * P:
                return
            A = arm(t, (point(r), point(R)), (point(0),) * 2, m, mult, extra)
        else:
            l = S * r // (2 * P)
            u = min(S * R // (2 * P), high(t, S, 0)) if k == 1 else limit12(b, end, k)
            if u < l:
                return
            A = third(t, (l, u), (point(0),) * 2, m - k + 3, mult, extra)
        x = next(data)
        if x < 5:
            for p in children(b, x):
                rec(p)
            return
        x -= 5
        if x < len(DIR11):
            ok = supportX(A, B, [DIR11[x]])
        else:
            _, tilt, _, n = SECT11[x - len(DIR11)]
            ok = testX(A, B, 0, n, tilt)
        if not ok:
            raise ArithmeticError("failed path test")

    rec(((start, 2 * P),) + BOX[1:])
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


def paths12(parent):
    paths = []
    for i in range(len(parent)):
        a = []
        while i:
            a.append(i)
            i = parent[i]
        paths.append(a[::-1])
    return paths


def pair12(parent, m, j, k, l, e, split=False):
    paths = paths12(parent)

    def ok(p, d, r):
        return max(p) <= d and (
            r == 3 or p.count(d) <= r if r else len(p) == len(set(p))
        )

    for a, h in enumerate(paths):
        if len(h) != 2:
            continue
        g = [p for p in paths if a in p]
        if not ok(list(map(len, g)), m, k):
            continue
        if split and len({p[2] for p in g if len(p) > 2}) != 1:
            continue
        for b, v in enumerate(paths):
            if len(v) != 2 or a == b:
                continue
            if not ok([len(p) for p in paths if b in p], j, l):
                continue
            z = [
                len(p)
                for i, p in enumerate(paths)
                if i not in (parent[a], parent[b]) and a not in p and b not in p
            ]
            if max(z) > e:
                continue
            if e == 4 and (z.count(4) > 1 or z.count(4) + z.count(3) > 2):
                continue
            return True
    return False


def unique12(d, m):
    return d.count(m) <= 1 and d.count(m - 1) <= 1


def walk12(paths):
    d = list(map(len, paths))
    for h in paths:
        if len(h) != 7:
            continue
        x, y, z = ([len(p) for p in paths if a not in p] for a in h[1:4])
        if max(z) > 5:
            continue
        if max(x) <= 3 and x.count(3) <= 1 and max(y) <= 3:
            return True
        if unique12(d, 7):
            if max(y) <= 3 and y.count(3) <= 2:
                return True
            if max(x) <= 2 and max(y) <= 4 and y.count(4) <= 2:
                return True
    return False


def branch12(paths, a):
    labels = [a] + [i for i, p in enumerate(paths) if a in p and a != i]
    return [-1] + [labels.index(paths[i][-2]) for i in labels[1:]]


def covered12(parent):
    paths = paths12(parent)
    d = list(map(len, paths))
    h = max(d)
    if h > 7:
        return False
    if pair12(parent, 4, 4, 0, 0, 4) or pair12(parent, 5, 5, 3, 3, 2):
        return True
    if pair12(parent, 6, 4, 1, 3, 2) or pair12(parent, 6, 4, 3, 3, 2, True):
        return True
    if h == 7 and walk12(paths):
        return True
    for a, r in enumerate(paths):
        if len(r) not in (1, 2):
            continue
        outside = [p for p in paths if a not in p]
        non = max(map(len, outside))
        if non > len(r):
            continue
        q = branch12(paths, a)
        if len(r) == 1:
            if non == 0:
                if pair12(q, 5, 5, 0, 0, 0) or pair12(q, 6, 4, 0, 0, 0):
                    return True
            if pair12(q, 5, 4, 0, 0, 0) or pair12(q, 6, 3, 0, 0, 0):
                return True
        else:
            if any(p[0] != r[0] for p in outside if len(p) == 2):
                continue
            if h <= 6 and d.count(6) <= 2:
                return True
            if non < 2 and (pair12(q, 5, 3, 3, 3, 1) or pair12(q, 5, 4, 0, 0, 1)):
                return True
            if unique12(d, 7) and pair12(q, 5, 3, 0, 0, 1):
                return True
    return False


def facts12():
    def require(t):
        if not t:
            raise ArithmeticError("insufficient projection bound")

    def opposite(h, i, n):
        c, s, r = point(i)
        require(300 * free_suffix(h, -c * S, r * S) <= n * S * r)

    def axial(h):
        return Fraction(free_suffix(h, -S, S), S)

    def ratios(i, sec, tan):
        c, s, r = point(i)
        require(c > 0 and r * 1000 <= sec * c and s * 1000 <= tan * c)

    opposite(5, 1088, 166)
    opposite(6, 1472, 194)
    opposite(6, 1184, 185)
    opposite(4, 768, 134)
    ratios(1088, 1153, 580)
    ratios(1472, 1297, 826)
    ratios(1184, 1184, 632)
    ratios(768, 1073, 390)
    require(3 * axial(5) <= Fraction(127, 100) and 3 * axial(6) <= Fraction(145, 100))
    require(12 * axial(4) + 3 * axial(3) < 5)
    require(3 * (2 * axial(6) + 2 * axial(5) + axial(4)) <= 5 * Fraction(130, 100))
    require(3 * (2 * axial(5) + 2 * axial(4) + axial(3)) <= 5 * Fraction(108, 100))


def read12(encoded):
    return iter(zlib.decompress(base64.b85decode(encoded)))


def verify12():
    facts12()
    for spec, data in GAP12.items():
        replay_gap12(spec, read12(data))
    for spec, data in PAIR12.items():
        m, start, prev = spec
        replay12(m, start, prev, 3 if prev else 2, read12(data))


GAP12 = {
    (6, 1, 3, 1088, 0, ((0, 1, 0, 3),), 0): (
        b"c-muNVqjurV9jA=05WnIm{NfN#AE<bAPxXHp9Ja"
    ),
    (7, 1, 3, 1472, 0, ((0, 1, 0, 3),), 0): (
        b"c-muNVqjtgq8ujHR3Ht6IjIaxAOr$nfm8rLi3E-"
    ),
    (7, 1, 0, 1184, 0, ((0, 1, 0, 3),), 0): (
        b"c-muNVqjur;Adh@Wn};|8FEq?m{J+)QoB;YT&6mPu2cv!6)XefLAe0fcL>J"
    ),
    (6, 2, 3, 768, 0, ((0, 2, 0, 3),), 0): (
        b"c-muNVgSLqR0gJ;oK&XNR0c^&pg<}^Y7UUd;pb-sD@bJp0sxIl1=a"
    ),
    (7, 2, 0, 896, 0, ((0, 2, 0, 3),), 0): (
        b"c-muNVt~QaR3J(PGwQ%JQ!0qX)Xk8}1mgFwGBHT<vqF^ug_u$$nd*QHR(^;mQw}Q-001I}3|#"
    ),
    (7, 2, 3, 1088, 0, ((0, 3, 0, 1),), 0): (
        b"c-nnYK@J2V2s0+0=at-e!*G{RZwqL2lieAk1Jt$yt+(?P!K&jc?B3k|g0KPMMx<Ya2aYIgb@vA#xVoDYnpfNxt"
        b"@Fgu85z`U*(dExvN@Mhgc1T1*~u(9!Y+$)s6Z#BJTQl9X7jLq*l;?b1-OM9L}pPbhE^O`Xz4jJ7KFuZp#`2r;%"
        b"K}ad@M<RiumorR~rDS+i7}tp??3$2Xl3usfq3>fJvtMBGAD=_2D)~^_zCkLM#wODqZg}!TU_LlFylVO`EfNw`V"
        b"BFh+2OO2pcL8WW6B}<q%;)$5S3)2G0lc7@{H"
    ),
    (7, 2, 0, 1088, 0, ((0, 3, 0, 2),), 0): (
        b"c-lQr!4U)@2xFM>y)|7i`B8)Zq3H{eU3D~s7{J`#4VVL{4lse(eh%pauexGVKz5e8+#QQ7Oirp(eoS9@RW);XB"
        b"q1^vI}&=!UeEoE38A9ZG)YXSZ<T6fiMK7KH+XKZ@r&hqEyCm#kD#V7jx+;Lwd-2fFMGIb%a$i$Zu(L4xJm?QC!"
        b"-8Uv?$i+AFJ0N0jWv^"
    ),
    (7, 3, 0, 768, 1088, ((0, 3, 0, 2),), 0): (
        b"c-k#a!41SP3_?hGcczYV4}P7&`P&`(uu~}}1Y!h;#f96$^%@`0%;GItz644XJi9F{;TgdWLOwJ%u%ONP4%PVkh"
        b"w2?F*$IJ@<X18hOr#QLsXi=|4yc;UzP^xV<Cczqi0BqmjM%68ANGJIJp"
    ),
    (7, 3, 0, 768, 896, ((2, 4, 896, 2), (0, 2, 0, 3)), 0): (
        b"c-l2i$qm3D46`id-I*9Bzs?Z;$<no{kce=M4?qM1OQX||E`#7IihUAHWD?0V9-+Z-#zMpb*DGmSWvZ&dE<5&EB"
        b"I7=Wv&d^8y92g4zG#=wHO$gpjuPo8<+fFBm*z%YgNx7e<cZ|p;6I|{1KhtVZ2"
    ),
    (7, 3, 3, 768, 1088, ((0, 3, 0, 1), (2, 3, 1088, 3)), 0): (
        b"c-l=-K@P(p46`il+&A`+8*hMnvPaJjRI8K{$4(3s5EnmCD2365!3Yiv(3Rq9rg<=uP%cKf0VD7Yra6^k1~S|c7"
        b"Goh8w_q${abevK;quy&M0aUmGA88ZBDF=9#F@gG-Dg;aRSF`{v|#js_Q6aR>#Y6xumVcuq>k-i>S&Mt@Fu`LfI"
        b"Zp7W}gj<uesyP$Dy6^a>3tu+e}}uZ<o8z|Au~$&kwCMRnY"
    ),
    (7, 4, 3, 0, 768, ((0, 3, 0, 3), (2, 4, 1088, 3), (3, 5, 768, 3)), 0): (
        b"c-ke4!3n@X5CR8b3$qx1sUi7anvRzP1sxc~X#U!q;~Tk)F^*8uu=eCqR>>=h4ha?5;HmQgd$$Wz"
    ),
    (6, 2, 0, 640, 0, ((0, 3, 0, 1),), -6): (
        b"c-l2h$qfKO2r?w|wx%t{pEXzjHoZ7zJQ6T~278^Ui3Og8uo&j$sFWZYZQ3?4hKGh{&2#OBk#dR3N#X{q&=ez>i"
        b"0^_q>qm_s-H&RMIPm<Ii5qG"
    ),
    (6, 3, 0, 0, 640, ((0, 3, 0, 1),), -6): (
        b"c-muN;%5LNRwf44R0jT3CJ?6!NU<_7F{H8r03KQbeE"
    ),
}

PAIR12 = {
    ((4, 4, 0, 0, 4, 0), 0, 0): (
        b"c-rk(&2EGs5C(Bx%qP(XJk=-g<jM5FJ9qv-(ADlHZDW&e3=YHm@ePc##v0qW)_?_kc>@7JCrEdIKUt>H`o=>*g"
        b"#h>jS)!RTRXK4<#@OXl6p|<o-q;b9g)#CZ>G06I9-6^<RPpW&O}mk#2cie0(Pm;Ny}`}2hMTf6q8i1+a>N;Dd`"
        b"O;m)q|Z-AVrNnJqkq*6s>sxaYnJN_~;9S6{G4Eq&V7(hYcC@F}CVr^CTEt3lz9fl!^oi2UG6fwY>>T`))#X?UZ"
        b"9+c0}QY7YrkV=%Ud{2(fHF>_p_k?ld1`ng~an*jaYP16iDnUFA4Ywmj`(Rd`X2heYy>Fl;!rP-P*#SVC47QO_`"
        b"DX;4HUhihyOlB1WS6eu4wAQ=^bI!R7f3V}u<SW4R$xV)^O3B?%J9h9p=X)+8)2(NIhpgco%DUkg&N2e(q&r_Hy"
        b"#KVjKWj(mZ_5I0Ex<e3wSfQ#Kxl){zjsH9Hm+#2;q_9gzX_vBeoGg!WvTl}`aN&qlyF@@1zIGF8H{t2DC^&Naa"
        b"%u!G?1Q)m+D*%z2<rsag(9$Ws(l&impXn+D6P{c9&+zSJ(PA*eQ}1hyJ3^k9L)e5ZmBL5V)>B8+MQCl158P*?6"
        b"diukC%jtUUCbl{4~4@+MV`sM_^IJl&3N`<a*CG=(plnW#qVaU<Np9h@U!`taylV=j~}V{Idg}xbS(j"
    ),
    ((5, 5, 3, 3, 2, 0), 0, 0): (
        b"c-pmETW{nxmL_$n2lqqgb^l9egE&ETfJT5FAoG%WVbz$Dfu>68k_(Vwgtgw4-LT3=m;Ujd8!46B?qq=(ph_2B4"
        b"iC@uBPpeoPSQ*+IbD~<1}@7@rj|N4c&VVc(jN-AESDd+tx@_SQ$MPA@RF<iM<_HOGi8kW=u*0G43dNgxM;dz$E"
        b"7|mDk6QpSQ4poM>H1i67HuL278{LJGHPl)On%L4UD}Yg6B}PfcE-r;@)A;GbCIs&z8B&q{vipsfsEss@coBz|q"
        b"VmGcZVclc@`!X`rZ5g`t6=7+P0Gb=n+>P}L>S4?A|)qDza8D0cLSOeCp!n_j%7TV~8#D0=rjuu<r$sPZUVQ{Sd"
        b"IaHgE9p~RC2y@z+lP0YoaiZcL8(1o}q#z1@|9L+BY3doeocpAx6z;VHaRH^8y;ZHa0i9=gu>2bsAOPDCOZQ-Q_"
        b"9!v`3hAMo6-c3p`P|j?j63U%UtV?W)jeTORrf0e!$x9sfD!GE%E^q=>*flUEC0tNLK^+Tl9FG!*>H02AyznS_-"
        b"E~B=;AvTl?Ys>Wxg&D>)LcVNA;VdqZt-TZz}j1#tStOU3CWE?9k2Bb-MSp?kEj(zhnHfJ7OY3FtfeaNk$BFUdi"
        b"xH3d3*r+IsDW@9z>sDoOA)}$%WptA{v$}!$UrKCRv>>ZgiDYmAcVA6o9oB=^727_>7mEgsh>c=!H8i;U_oEU0}"
        b"AC27a$p7vM?;e>mRdXDt12iI>kxSM<6>r&{*J7x;=UIu!g7<=<)p#=S|%aLhPkC)og_U=h`Y7yt~vDNx~+6wox"
        b"Q2i>+%)pf~zN>yl8c$qB6Ie7e-P8K?n9ziyNa*=ds9$+MNVfQi>UjCSdhqrqs0dpV022(CZ_XZMu55g@(qy-WI"
        b"`Jyo_uuVadqF3O$*BBNSJu9i=H;@bWhVib6iI2Uo>{aKuZ3mhhI<j$n2en<Vr457#Fn-}3-yf-?etfjdQ^yl4a"
        b"AL&*1_M`dkHAgmIWRelNGdlNCowF&BQb@52DVOft@I^@kE)23c&mz;^+6d}9o`a%h?UqDnkZO{*fZQKcr|#NRT"
        b"rn#bQ77<MM&Ws@-uk6%pZj2tm40(4L4&7TmiBP<|G)|<Z@GJ&L1O3AM=?h7TE{RJNge!OJr)v{k<j=7|GJwx>W"
        b"q0d>lDKSH;6*JRKOw%*Mz(+m-^Gi}p2R2#P;qjbu1zVQPr|7Jg*+!U^OI8H2d^@V{v5^)hiwr^K3~-d~q5S3lt"
        b"8{j-*2bvV@^T2O2CUU%=wn{`)FY8E;RdMxtg0@7=ULzwvrx*4=NkG6~z?lH~=Gy~p4tyx`<D1k?qLVxc98Pg}O"
        b"bE>l>U6^;@RYYgGaO%Gu#8Pg!u8_~ObbTg4u&VUN(Ct1kZ_@SeSo~oL4XF8>iY{7=yQ-)^RKLk*NGIl?Z5neBW"
        b"xFv37Rq!^mlooEO2JFIv{QnFg3U{rtvt<Zo}(M)SW{~pvrfvLqS0z%0VQH-O!WJ0reIiW(-~D9Bqm5PJB%>c2j"
        b"Yhrdud#TY^P}Kko;^^Aj}POeVH~{J2HiuQah&E7A_;ruFZB3!SVe#a&QmUKaMgvBDZC>CxkGXfM84{n@lJMO13"
        b"5E^ajNy)Cjd~C+mNDLQLThQ=l{t2r&+aFohs}m<l{r$mY>ZRT%?>A|pWsCV+*8%o3>Xo{4loErp_y0<Mf@K@x6"
        b"EN{|@5?y{1ZZ!c7>M{wdD@(juxL9-=@zf95+G}qSIPL+DZIFfEH&wC5d1Rf47paT(V8ej|M0Fy84#FmEyDn?+r"
        b")PsdsZV|57y|9Dxg^Qj~YXlWxdIK@k<Aa)6MJ6DQ8<V6*)xem&6xABkxCNV|RAbp*K;k=K1Pd74dAtQEf*KkmH"
        b"Cx|-b6l?@(qg=(Jz*qDY92H(6mTmLIXNNX_aKCQdc9Bf2X0y1>4FFiUM!YS-CiH|;t7xt3nG^m@Ni&)faz|nVC"
        b"eM?=QM3No>u5N9|bMWD=%6BrUWJNIb8#0;M*+mf&XrC-gelcEKWUg1|-<i!I?=WXue-c4e?M9&I6&6J3^<L14E"
        b"57v_TfOB>Y?=CdJo1y@GmdoVfTkcpHQ)9@NuVjp(-Ca^SLzm7b6UsLazX34Bv5s7cY-z<3+hA|Thqf|zUp8ilE"
        b"9=>zXvXFFie+X;+{jF~E2C=yp0tY^&G)TEg;dE_QeLNy0-ALBC@dEGgOMejM0v0^dhtSL_*D6bHj5y}Eu6*ssE"
        b"4G_mv7D~EBTFjP&`tyVC-z)vFfQ2C}`e@vM=Ln8f?&ri2qT>z^kcr?z3yJC{_{9#m_Hhg0?H9~A3rIC|qoSWe5"
        b"ibFGy^y3VzAEt*T_}k`ldzEBRm3Yxh#~?X>J<8ZRq+34`fnmT&$A(jaxQ>{=Y=||XX&9)ls%tPN~{zhjdZIRk$"
        b"3Ch1+yC#?e9P}`xUSBJVX7}t>OiN*iRQ1Yc{7#kSAaBub3sKTFzOct`p3T;r)oK8}mXCm|jOlc`b!zP7gcE_L%"
        b"4>K$Nmdew{`f0s}ooe1pp(AU%$8L6FAS&dYla$#N6=bRlqRrj<m>>6}(tI2fjdV_apm*u)WKdfYKl;(VMi(wNq"
        b"96738a0UkOAShU%Q-r9-T=|z1#6L~#`YROs+@JM(824oE=bNA9-!c2f++W_Z;(K|~1@Pg<~GZXvxHA8`41dIVC"
        b"9HQ_~WZww+yJ_hL4~;p6ou+{-%pECkZ%@G|N6o`Qvg|hU+(4@%wgJ=-CUGZxzamU>r*BEy1kFFC0QnGbA#!=b7"
        b"CTh&7mnabdb>h4b_95m3p3$`k~UWq<&0rV6ue#OgxDT%dxp@<Fi4MK6{7Oh5d!-aMi8(^QpIu73q!ao)kB+`fW"
        b"WV!uWZ=NHkiP%VgCsdJc_-?c6d>J&onw*>|Rq<W9ZVaCnTAfF`}fS*^o{z!0aZ$i45a|6!p`loS8vJDMM(5{=W"
        b"m?-vV|lDPeEF;rUH4!IIPcu7w|3B*4$@Twx;&;_9qaOinT|gcy1l8Oq_1+a2Kx($W^eB?q}Scz<1oJ(ilrg-1~"
        b"DF8E3?&vG))7`$5Mxt*gRg8t^X!M7&+6O;RsYGl-%$dN3p6iJpM$M*I33F0d!s@rxNa9hs@t66EaCZ@qi%VF5R"
        b"pr&RXCAQCXBI0TY*Wws^AX=OK1ieDAp~r@iAB?sg5?k*hxW;JQV1OX_)Wi@$P1B~tH_HK`;edeAfFyomNzIEv0"
        b"nD}zmMlA77|4j_*!mD`8BpzL4kQzRz<w^1<`tm_2~V;aco@ImBi5uv1I;~sG7NN4w@%@D4<bXdf^tPm9<KC*U&"
        b"*=;V!`H~&G$v61M0$+AZ8s-No_#eR4o#?Qup1daw*&%IdRdA_Wjx`b-a&87Uo;W>DT6lnCiRinc$xh=Pm5MiTb"
        b"T0?>@3dyM<lx)%rH(HVR!G#zGl!4B8JfXl9z>ox{w1Vf8!ng$%6KVu3MW?UWm1nDd@jbpthq2v`r&Z153mNC=U"
        b"fM~*gm^B95yO7!w12Tl(p2(Z=|BAO6s1ot(UcUg?Po2fGwLUvkB_@*|zGKGx8D;7MGn5|Q;2$ZblwHGXjm`TqW"
        b"GW|&epF(6hgGk3PTZxFffR%*98Z&u4InwxQu-tHrL?I=|&A%X2qQy%J7)efchmjJKPslufB?UeA<6SG5ZP)$@6"
        b"Y*G(gybgFIH_tA45B>&qim9#_y}E);EC6Alm`Ogfy=A*Wro|N1&Ovz@@<JVlMN<>{5ae;jf7jWNZgle>=e%=yd"
        b"U-fv4stp=96d=9%)x@gRWR4K<+x>{U)^ICT*suJDE22V)IX>2`%Ay+``1tSrWlaWCT2-Y`kz}hrkj}2m`_9RJF"
        b"~wfnu<<fleQMtk_SEPnyc4&D>?1;`#+&XN#DrcN?M$<sdVty&n7v)_C1t|8<ubLS>f>9QK}q&4s-=f}JI8`~gs"
        b"<v;r$KuOAVmLO>a2M(U)&PCMEGGY%`9z+1f5xI5AekgE{yGKm;{oEo^l_g-M`=b7bRO-rPTuq!5{{sn)O+`gHB"
        b"u!6q#>#%Q9#V%D<gjkn!k~q4a62&Z^AhC`UMb~vqv6nL-ERm*=B2L#)L62ArXt9|uI^pfah3AO*gb1y$n%MeLK"
        b"XPK>hWE43i`g0i{?N~J#U8OcP`@*@WeBC$`?R<QoN~>54zLK?!yNWpfcsS)?>fra8ZAJY>jE(dHQEy(@uaD}zP"
        b"|3_CS!58rVU0sk1KjUp|a=>zT-PLLk@^AOYR`Y&1q+fE@qLY`KPe7?~q4ihYAk3pB-r26;Mc)>$^eseW&o?&+C"
        b"C%>U!1<jZY_jI4|5NqdqG<&&GyMxfSky;C`|5VdE?q%mW^O;ZbE#6?E2pBL{v}(Vgsp;GnRC*a4j_S~7yPbe9n"
        b"?3?FI^L%0?!(Lvb3Wc!*{f3TV;w<2{jZox^C6(QWx+GnB6L}H1>6lJ%=9!YGQ{r@mSE$yb%T6X0PVfyUi$P1r#"
        b"z6be0TTNpd_YMZ=g`3+++W2X`-c3lGt#cq8HpETwF>Z)E+W)?FvK>wvqqrH4giz2syJs&iXU8;j_F`+^OE<QsE"
        b"n%x~ZM2@OB?)gOanC1lWNN$VB(Y{naDzceKP_%L?9^6|rOXswgjg%2HZN^c0S#jWfKsZVuVKJ;pcl{@#pN2a-M"
        b"<VHPL@EpaFKjrx9UKCLZ;X>3R9^ctVkSQ_Rk|dV%nw;*(7YNG`zp<{XiF*9g#FdlJ;_p+4^i+BRs9F9FmA|tNR"
        b"nN&UO@VhuYB69#04>G9j4y@m_cMIl?7Kwqd*}vGYZg1TLSX{cPdw2MN&_c(D>68*?wGpbWx!zrR+FW9pL&Gna#"
        b"afiZSMlcsEA<incn6HYcg*sl);>TvYX$o^Z}3>6z*ku@Fxi8paSAe;+YqGUZybiZ27PXOp}#TT7VsMuRR6bR>s"
        b"6fmzT5ZV+Q`4~89;&_b0qO(q%#rb%cfFnSh_O}y02gvqEz;kc({XKuPRa2yS#N2!4W{1CqwwY<~KKrob-FD80e"
        b"2!3sBjfe5%D>*$MSNQ05>Rhq!f(Xrc}b2)kPP)x`1k_hA_I#jLAc%oFyP}#<MUeLEf2O)8%DXf<S_m88IMo-1m"
        b"8=-@I@EI3IY5-P|+^E$xnCBcM3OKuT=2qc=QrniO!ymoQFq4d&Fb9;YH5;yDo`}?24ZZ&#^hRam+Je85!L#22C"
        b"#(@8b!i4<B05Ia>U3%P1dawtX~on)}7@F`^yFkcVhF*{6H7)Q3WUPCkb{e@egM6OjxIyqPbGzXYwB&fs?z{*jV"
        b"z6%X6NZ+3|Ziyk8?g9$*Oz{g_16TRtt%@8Cbi!wcZ;b0`gI^N}U!Ff0*gtOAw<}U`+q8AvbMJ~kXV}Lif$Y54X"
        b"&&Q};Vyau(-%Q+x#4gd|;YXiB(5pL3>{&1dA`0F}C>k{d&Lr5OqCkRP><}E#<|Lh2V)X!3cIo8Ev6GMK5{I8i5"
        b"<xLXXrrrza`Y|63fr&V!cXDDcW(Ac#`=s;yw1=e`IC!kI<Z?7z(KO=<lqa@3`7bE74dLvcDO`iqho**#A7>~t{"
        b"p_7wdL7CFW{p}Ruz6WDPK;W96j+V5B!KCG$BINHvdLdI1x%-KK4ppIXU~w&GTmmObV*_?Cge5%P<McSF;e}>P+"
        b"P&{9qAHpOjKIqAzKLdF${K)6P}jV-uC1FW$!QWs3awTy9Fg;m0@m`~yW6?JZ|aASOOgamR`}axV}&cC{1#g>Zq"
        b"#q>EX>Pm4vG{Y~kg@}KjC#KvFpzx_P>1X5|B|9k$AeD;{XT0vc)KV9;ZmmtMg4@^(u{))DdcLor`V5f8K34r1;"
        b"IC(Ru0O7O1idD*I(KZH&YA)FzAd#+}jS0zh700M}NqMiUV6+K`Q{`O%N6I=&0l@tTo$`0U@8dgYR=p)3=zuLp5"
        b"$k*4s`_qb{Gx7F^*=;1D@$JM#AoOBPXe5nW&Z}ZN><=mE)vE@!8uNS<TcereFaqo51u@ZsJ!Nm&nk2M++)x&ZY"
        b"9w`FubR^LqvEFCBLcf$mQS{E!E;%_UjL^Lg@VVcW(0Q56_*_bQG(s9Cfd0PA(L=H$dUH{O_|liwyJMa`hcoicF"
        b"wmPV$O^L56<$Pw<GJi6xfruRkCcFPb(H3-`z{U+07TALQus6#"
    ),
    ((6, 4, 1, 3, 2, 0), 0, 0): (
        b"c-rk-TXWkumL_=7gY%&LAi1}!t?GH0>|5p?@)(qB1X>&^s$#4PU7lgfW!i3A|9HQ10ZG};B$=dpyS65!kRS*i9"
        b"Gv?(fFl!`I7#Jl!q>5j-Z{CwPtx(b_vo}XjjWB99?fWihp~Mp-((Z~^p?Ho;34naTU`F~_ANbF`<8pqoY=Q-hm"
        b"*e7+xzDojK$Ya_m{zR-9x6U%rUlzvWu*1nxaWgbG*91+N@0~Uh2Z)gCf#}FKm+L7+=`P6c@%m1yGZU0aaB+b6b"
        b"47u+gz2AQO8`bLJM~%p$gpjVebUVQ{x>8@;p7Xf5+~okZ&Q{~oQohh&>6mz|3f=MtZKZ{nGYU9!B6%ysN)<M5n"
        b"D*Di8yqQtVPT@qP{7FK9MuRFpRpla;i*w|VlVnT0m!{{Xgu`7NX$rxP9G;-GrguXBE;)36${SeFa0z@khz_O|t"
        b"JQKEdj=LORbX88)GZXx_`B+Fc<?HePM8`kr?f6B94jTOwjs9D2qZb`N5R{1Gbc>-CeOMi{EFHTl=kHxwZAWqbB"
        b"c~kk7)Qj>+vr8d3nTDZef(Zs{9Pu={x25OLmz_e;dOuljJMef&WvAl{J}-}w?V9jaqw~f)hPQ4p?=djH@@UWl$"
        b"#t{XKtW#8Ga@%KE%nnP4e@|Y^n3c#JeOf;-o0(M^@f^h;K98Dta&Kn{NREZ(+c4IFG8qt18JGaWVusPHr+WyoC"
        b"iI+|p0vUvAS+x33IpcK8AG4j|6#L>d`22<2^*Ga`yWk!AfulL;lrIbFnyW?)X&#y(;$`vhBV@iY5)xfF;@2^mO"
        b"sc0Dk+7nX(>+`)d3h7|ESv1c-9&CX$w*oJ+CO%^GpjrR$83hLjB`>@i%GsoWJr`-gVe5$1vHI1s<gt=1WJswp~"
        b"L`BCFL$L}}L1sMgkp?Cgw8AIp3?ugHqs_E2z_Xep`6QZF$!W!s0A@Dih<i?KMILBmMINweCP_14;p30>O)_Lem"
        b"1QEF42~)P@!8rhELQ#a$gYbeXfk5VJ>mi1J6cE}VVT+n7YZlpx{buWfliABU*h{DU3jkm5lYa?Y@N$GstFXJA@"
        b"JVc(_DV!gL#7EHj77h7*_D?{xIN+#`EuwHvsm}adMg+8NL#+j-sC-Z+IGIL!HdGH_WB{{0436fKuJ!c8ebm$Vm"
        b"!rZkU-3R4m<9q)WRUHFpYWTi}-wip7nfipWkos6m51K|??ei=Su<9#2j*;wtP(=sf8_7J$%$+htut^=(H{-bBA"
        b"!OjHSX3+`HI1M+*5$G15ewA8JNPeI~yt9qOk72B2FE*k`@fBRcR21p2Wt`GF;6O-t?2qd~;*`fHfP%3uxq2}cQ"
        b"sj^%AvP?;G$?LwbXiSt8(v?}VKKhBd&8GSZUhBekXVhSHFXPM0Ga6e=@FO9dT+)#2EXue6d&9g1A<iRabCdJ45"
        b"QFd$LhQPE3>h5D7wAjU+a1!Ci*&KmCI_1oej--2d$}!N+Mf;Ep8Xl=5jyu!sKs(o^F+6KZ}8aifL;Y#AK0}*=Y"
        b"-VRebWI3pFk%vIDQ%XGf`6r!y;pSrG|;yC7C@jp!jO7SOmNmVl7ibpRjHRX#2#D=k$oAYY)@;=o!o>dk`7Z$Cv"
        b"Oec2}t7TdJ8nAq2<3VQ#(J5K`g=b$Kzw#FmD60W(Xsht#WKho+YCCY!Q(+eKAFY^*LCX7~=mjTn6)a<GGqtkhD"
        b"%bgB7N!&#}>jHc7cR9sJ`Tqol>4dULA1aBJ-ikpUYeb9_dvo%c<B7`YV&JRTCiQXpiitvf?#8^zi82YE5PZ%@#"
        b"N2-eDR?}dS8d8G$gj2bO9~aisBN908YYg$Qte!11%rU(s_PAh^$s|L%!Tda~E7*9^y9HZk9u5nAPYm#*<IVx-g"
        b"paW{)W)ZL#pT!qI+0kCP?C)o;6B68N5}qOrSSi5(Cc0cdKH)K=+AN^b4CW99!7l0`k>1|?$@zfMW#gb!LsXEMU"
        b"iXPyeyXKHA{5Ui?>E5`s{3^ZWH+)JqrB!I-YNE+r(~z#}xomKv7eMXjgP08qS^Mg+0X5#w&ujm(ZdM8&*8++~T"
        b"M65LC<gB|W;3NU!2KM)QoTc$1VH&QooPj%5qxvs%Y@oDHui9yJdkJ3Uy}TGu65lvb=mSiG}}Or+QxEPf?RoX-t"
        b"s^_z6FkAKB&^}xui+SuKh_$o=4_72a$<BAY*ip08KJ2y9CQCiCvwNrQ~)1_mCT!)Yg2syn)8jK5Qn3W3X=bWs^"
        b"Vq`n?TVFF$k@-kH6)u#(>!4ZzI?e2_DX;J7mYiCOCSdZXmV=8keYEx{;`jo&uH43hFk`*~r`(+EscTyT%Nc^eT"
        b"naB%N@hq9!clazgfJs9kKGx4#5{I2)gq#~>i{S-om~x=S(AX*L0l4ABG)Zen|KEP+~Hw%btMos@)3z&%v@+y)X"
        b"KJv+gd2$xX=L^s+lB8@0rqV(~GMR5ko2H6T-H2?L1X^__3~?RC@-5rAXPr=}*mcO8T7sb9yA*TIR84x!@PxAMp"
        b"pH5nr@fkH%e4cRHmwcZ$2#I9x?Rcg0l>WOPY>EW@TUjO_6&ttfwUzd@Ed>hr$}dDIkhit{VrSGG45b@1!TRRP0"
        b"_=Q0h9FPZw#sbCPyxhbavDMR4Y(QONYJu!n-(5iovCH<iaI?rn@-&F?b>mNV5@bSD_@l7R$p1z|u1K$?Uu5lMj"
        b"05u_9Nh5DyNowO3qHfp5d3uC@MuRmMH{YwDmEtPt7^xau+>-Q|>X|et7d&TbUPYgIWX+n4CsO7x{JK^Hf#0OVQ"
        b"&20}`g^({-7YQ$CENx3AdFte%Qc&{63$GF+e$-JI5+gc9Wb(L&pdfOz#vaEYvb7+qxWG;PM|t;byi(nEsyMC7&"
        b"TzVbTj_JP>|2-sWBht%$7$y8G8|T<`#IEi`bq=ik0OuwY=jPUGWOh2Af5=!-OW~1|{4*dPRpEd&CM+FkDnc^r|"
        b"Z{wdU$>CP{qViqq2QrmSXM*QY3whnkPSd}J-0(bhn&QZl<1X~0Cz3mZKm%GxQXm4hxR#+}n3GF!+4ZXP#$;Ui8"
        b"c@S*MGr;{FxyC;s~Q>Y-K)*|J78lDUP*c0>oDNC8R6xF<q{aeP7NXC*$we<IZA)PaNe2ZU~xZ4Y1Tge4`%h{69"
        b";vBvC$DHMe-j%{28(0CBo~GwHI~K$Te5-OUUepzP8;E#FKXhq6kPYA%;iP!am*?nd3=%d1uC+1f3XRdhKv%ssB"
        b"<Q!!aEzZm(vY9<`^;;vuZ3JymFHg?m_EbYeIE1iR}XxK|9kwN5$p@Ev+oA*^~)N4^}x@w#eWN1z6ZdwqB6&AFp"
        b"=v$;<ZhZu3=_3n`m$LoJ1h5PS)u<Dq*MA=_XpO5`GFgB6-gqVJKf1+!dz{ZOJtSJe1Jym1$cFClQTX*^w>FHrD"
        b")t6of&Bq=5{$<$8j9py+c(db634Ds9>s!p|$L=1$GE*uBzfV{Q9FtCVOPD++5hSbgXdCbpZk7<K8Qahjkct8|X"
        b"#M(cI7--9X!bipdgaZnO5$AAZV4XSjn@pdI!dTd}<E2S9$G36e=L53D`BgD<CrQB@zh-Wry`fLwo>?M@n^!dwt"
        b"89VxjZg?b8lzR}d1*IKlC@ZsCA!WL18I`hRYLz8^!axqWWnQ-=W+1~-g0{isUEN9ePH6{bq7;l|`5#7k5zl^Q>"
        b"Aw0$s0FV%DTT>iN6WqBVe5!#x~9DWNS07tq+nT=R-3D~E~SD|+9>csFa|<wh91B?2y*gBZ#P^T3Z!nan7ZyndJ"
        b"RciKasqx_mJ2pVZfe5wv-e)v47`r=OoXJ5QPRRn>Gq)wOHp<+51}hI-)F$f{8r6DD}Hv^eZv_kCy2JzvU>=1u#"
        b"g;daoHxDS=Qea!otK@+jG7d}DLY2J?z{-+Ni@lHTY*S_dP7T7$nq?rhYd?}NTl*0>UdS=tw33V9Rxn2R=g4Spa"
        b"eQ~_DiN6KpPrt7jJkI-Wkt(I&jY>?sSffQSX)`>(0c`QW_So=X^mdJt7(nuz+NPbCTduMt!{rx4I`j<U-6o0{_"
        b"uG22Wh)8inthwtkT6yhI#(`t(K!sa~7(@1Hcb1aNb@W7w{6NgO(Nb(v*;pe%TBnr?o7GsPWS*7x%td*iK7QFcD"
        b"wVX7hO1d>y}pdDU<GGPz^dUet<~a#m5A?ZHtQ-EPK+GwwA2{am4SYV-4)d_nl9k$Y5)`?N?3FU8oN54seD#Vo~"
        b"O_1Cv}Jtozjv@#fbbR?hjF72<&CU387RmJ=#{oO2@CD^&X<=%!&xVB1FZ;4o$Gy*g5GwzVQ4-D;$CegE2B{|G?"
        b"prEZ`ku(n<m8*O?2pYO|NBndyv^7%$kcs240%G_rwW9$;dZ6!6LWChg78!(6IKVlZ7Sg$}NGP!hCq4?y5fIWw%"
        b"Aa5;|zo8`cjQoMQKs>wCJX#>yTl$`1{JB1BsvU*WpBUY{PdJds}VADqaq*R4mi9(WF!R%y##9XKwQFW`!-t@b+"
        b"X2!0{S~c!KrJN<N!$Zm%B<Yv@@F2mDlAKgzudX>#(?tTWzFI5Tk|4Ih11y*9o@wvQN=?VA{%j~wqWYodj7&2pO"
        b"xSvAX&$nAP{Ax8xOj!Q!3D#67i3{WwJWyjHWu!eZQxH!zz1CJN>#4bzL4)IxpFFa)hzw2Z^FDQ)mJEDOld;H>P"
        b"S$!0wMr5xK^Au_f$LxA_o;On@zcb82M~+uv=-kh{(0AKaGdMo}`}_CjUV8Hdil(d^G<>h@}~)gkq1}Razxh_x?"
        b"iC&l}j_f_2$iH5LpIynJHcYS{+>)&(a~{bn)A4(#Ax)1_mE!!Abb{VngxmwFa~MbolB?dJA2>I^Uw8~HG0hTHt"
        b"Pv$Pq0U00)yGK=rCK)=|A#2Er?o2?Yq$a3dRmtT7$fd<V3X2Nbo=KPjiwB&vtr5Jmv1aK9NLo%J#hX%EwQ+B5{"
        b"Irh5hGUO#yOxxB=o@hMh$X=6e+WcU9Dn|&1>B-M8BY0?*R6F)z%TZ}wx-OI|YvE-|2Bl@z$CUqDDOj_?d3aF46"
        b"aP%^?AC6D&%=;}HZyqlMq+4stm!f69hLXV2Cu_8IF58!72CG2V3$(EC>U(Rm6fXCogvWe1cNjDl#CO797wahph"
        b"h15wUM(iP<+~cg4@&*2}yw|K839&L#J8fW6oDBg1N?DCq+LP|7jatXR?`YB%7LwSxFUmdQ3y^;ost#PxhI6VjS"
        b"sw?zE<|!(@WTy`T7DYUW>NoIk(FIIAC(Z{{=$E*x0SzL?XG4ztYvLf5xtnWN7Y1zxWJd_}td<$V5g3H$5R`ifN"
        b"i%ei*;<}i~EmidMbbnsD|^C&Ciu<eH^yOkq4w%`+5HvM#&*jxRiDENfLRtDeF$zDCt(;b1}X0$uw^AWNMttUdp"
        b";mE`IBy^iI*&fa=Cu2UtK*vZRjklRJfdV1cbVoL}a&$qC44=^szkuYE0>#N-NWsS_CYRL6=-|a}f*&8dF!5!7x"
        b"GNlmu$H#2_K95}fAHO=@MGA2TAPs36l%G>oWc5McEUT&*~Euh>r!@=d5<^=WkXS0Kpv0Z4cS06t(exdwZWVAbQ"
        b"oZ#$8aj${ntJI33W_&(Zp1f0AM=hk98-gGW~e~G^?oq={DqX)jfi+FQ4^C31~<(4Fkf4y-#e|eOJPSy>feB#P?"
        b"I*orIcr-f!r3)Wbn^p%1<OU3N>7?f{UUg_1eVatua19vsDjjQAhEdH+MUYSj072xhG@9cL=nvPEfh2Y0Z+SWMV"
        b"=ga%W6WOSeQmGiEh6iy4UnoomFrqZ#Unr1qksss=_eb@=2ts8$VJ3DT;LDYlWPDj*m05A$bezy~|qd)qI+3b}+"
        b"2l>y&;g8uk93G144m@x+w23%Bb(S*zYx8Vx|L~6?25BnNQ)IZvbhKuGa10ta*ih;=`|DR6_)sr1(ZlO+*jY&QF"
        b"FA&XAm|J-N1ayoa2`E=v^GE3x1`Y%ZyGDHp2wmkc66CPiTs3y7KINqf)hY&FLe-!>nUA>2+We=8}~5$fA%mGK("
        b"FTi-vi9d9QYGQ(mn~fiLjqqV`<E?vA`^HEz*UT(vZqP8U~NJ;YZIps3Cu0_Og4F9zf{leWfe=>VerSXi?*J#J+"
        b"Oi!Ab4Y;#7`WdCPzGfFA!UiH`d45vrY>($RX48%1RPh%c1x76{4=T@=J{IY&pKK=T|Y&8r|Wvk`g=y1h2+vs8Y"
        b"aq@ShV>%@Xky?LIvSg+ZxAEv&J{NU%1aDM>4{x;-!^S?Qe=}r"
    ),
    ((6, 4, 3, 3, 2, 0), 768, 0): (
        b"c-rk;OOM+~lIF7xo<sQu_3U6Tee&LHpHsD+WGyNsW|1a9!$1mJmwT|Ol3o1A6R#wblB&DBZMVk_0|KA<jEs!O7"
        b"eS>-n&n9m9d`9jC%YBh*R@GAV~pk-_~9-5G!|6~o|_cz@a6`7P|T<_yHTnz4x8JpLQ_;N)INE@JuB>4Q*ouB9i"
        b"!mvs4!lI!f+3T;G|8ecZuF*e5X?F@M5L0jV6Urq*x2uO5`<+j~dbnerX0n(@slk@FK%0!KKSqN;5&`87$_1jv!"
        b"G{B{Nf}1wWH4Pb~`fE1j)&d?F&g%yRWhnZANno<E0QNfUbc!j$kLQ7_8$HN7%rQoMYHR4p@8zMfbC=!cYhpQ@%"
        b"HlBx|oK%ye4=;8*+hBat~;P8N#ZO(*;j#REjUeW9mJ-xZ%r%->FX`qXS6`%oMV-p){d6P*4)FEGl2G!z$Q#{xm"
        b"(qsoun1j@2C>C{rg^Y63P<Ox)nbJf^=itZHhPT7a3B}YSS2u;zvP;5j!&o{v*~}tciP>OADXs%j)c}KG6DtQ79"
        b"v4$FZ(h?hLu=gYJm7}A=H*Zw+_ZU@v_&_jNZ&Eb?LJR<ji6qGRdZ#a3{`^1eW99p9pf=imnpG=h2k422vx0>Yp"
        b"%Qrm3>qZ2Zall!$gVY_VD0<-2&J4Fv&w<K55yh_z=blTvT`$Hh5;kidq#Y{RST0!o@X=CoJA4-mjkLhs8P`w@j"
        b"06aMy0L)s{J*mJb$l7!p^=ZYLSDUE%E>N45R1Uv0xs92I|CB~$6?Ld1Z`L=`hft>DKS@J2_43>7jbg-$j<7JB0"
        b"5|IMNWi!u<pL6`y0DW@Z0u&xF?tZ6#xWl4uuOwy7L>Fd{%8u()ZYB(+U2O9kiX%{B=B?f)A=+_n2^ZNWp@n8R-"
        b"!_flFl&s)X4Ra?0y{PCRRv751POu2*uvLDQ=((RinMj&WTK`_NC?<D{LK=Q2<f(`>vylSrvcez<q~t`m@8R$ge"
        b"xwUPG=a#~Q#ph0a<K(a4!#F-Wht%EqyV*$C&6^su)0$s8N_%HIlZCYL;%T<R@fRzomcR~K3`K8E6v;TmEj@i6="
        b"@(f%|)ppb*z2XQ2X^Pj6!QPgV#cW9TT8bq_<UhnNag39WGga!>D2V<m)h-QeA?!%cZ1wo|xxQ(9sY`GN^J5PsP"
        b"A8@PpTEPLV``!wP0@-lG}y5?)6I!v$A1m++IWpqj#4enFjvi_6IPoK-p)2M>h`$`KW)Aq9$RH1nimqVk@eLlf6"
        b"Sb;ed$57K;o{RWj?r}8&R(LHQf^{M=pD8(8RuZVKhLSN!?gK+|TP*vFKz*1CU9VC$^j!~b`>=O;I$ku>WhMRj="
        b"kn+Td1uMws8@7%Tt2_>{s(ARU*RE$3H(>7-v4_kA_1A48Do(RjBL-uspi!SWnf4Z*`CB->P4<H>-fH2|m0Jn3I"
        b"^1Az?NP@L$bfhcGvDB3tA%;8sVaKyG`|{jRfRpN<5eWS6|Q^9ys|8$=R(nnX%(2t$z~DOnl_ZM*hKRUG1~HW$!"
        b"G&!<kh86?}T9&k2FiosQwyG{NMt9z>L4&$YLWb_&sh&E-qwP1N=}>Rl{d>uwIVRaMKkw9JzJ>KQHDti~c#P@jD"
        b"-WK6_TWe7(5&%PdWPeyI5)!^+POA^!uU{6c2yH?#o%vIgw;yA)66(?81A6X}X4X{b{xD_oq>H($89%da;;J}z!"
        b"T6MU4)e7yX8QvIGD{z_{7D-7^)Qb~QO%*Ttr9Ra+IzI9^#;vtQ$*$zhB2u?R66>srPo8>LJDhfd;Gr|j-pwR{8"
        b"8pe$j7ib7>YE;qcsXKvc=rEbi{LsLmp&1-t#I=q9K{nz$s)6S6CLxC`er)kF8QIwhCbL=sM1(bFeR$!((7h2-b"
        b"cw2Y#(i|t^(oU~^uaACnr3nl9F90CfI3Z!jr2*4bm)`5=+hC0508iv_^3`%1;Pze2Pz?Tbm34!w0h4VTLZL$8("
        b"t)(aU3<8%myzFE;qEG4IRSeC<|Yc1Dgfwn$~eGr*s-M{D$}@S9e^vBg!OgucE?@wpl<IVX!UwSTeY2J!_S-?|a"
        b"k8qtO^9c5c8iI@E-%YCSRD%w;xV9!L<SA^=w0^b<&yt3j2w$sM?0LuRfDT12M;f8A&PUgWC_j809<iAd@tWHEJ"
        b"k+EG|vq|<<x25oXeS;Rz_O81%bp~HD^0SDAY-R4PGbOMt0BeQGG{taTfuzUJ3DRd3YlIb?1fpt>OgmTbgPqh#~"
        b"tdV_9*0<10jXSZ{cnK{*AKNW+5cLT4oDLoq(qfOhkcx~phFy`<yvL$#o4Iz&vw&fABRTsua&k?J+2c*7nyg_zJ"
        b"MCh)nr<G%RW~Z@C+NC~@$-=`ERm|0)<*`m2|ORMbqW;J@H$7eTIY=hKe@$0_IU?Q=Y5Ty^H?JV;6!wX7aeyniZ"
        b"j`T{*oXSObzm`ubExPhM0A1g;hHghFvEwTju0ejl$eWTMNw~u{^oUv!A;_?5z-?1^MD-3D~d3nKRC8#f5LPx<%"
        b"Om6yY5~>#?WxfEmNV$!@k`BC>dA9?=wA?X%qL9G6$argOs3VLsO7)(XF~DmgG%tXE))>>0ohh(&)8z-PwJ`9*p"
        b"-$Tk&ls^$O(u9qPE0kqN?a-G-HzFtkcxg+t>5otT%1eVtiEXFYa5rP^-Q+JEi5T<!}qj*8CALT;CCq9UTlfrjL"
        b"=n@pilIdN>I1dUdEL!)vfg1<I&;5$&*L8+k!F{ZFs5;^czQY^bb?V-QTPz^jpr*Z^_DHxKDM4)8(+*HGwBI)HB"
        b"mQS;POcMjK5su{cwC2?#636O*2%|$6bLp4t&JRS(A->IGep`)D^{~K)~IVqEbn23_JN~8wlM#;&7SKLN1~9@TP"
        b"VEUbHqd|+LUzz4Q`YDTrv+E7>9!~D%is~D9{Q$91J{$&6hMNOBy&)@x0e?K*j$N7NNl#&wCzT;DKik#d+T+bsH"
        b"1|YA(}*{D5voG*FtBO_okE*4Gikjn<;Z8DUFXsz{;$PCD;IH`gE*GH!Zoc<EIyTc-o*Lkf5tp+Js3(Phn-IDMj"
        b"j-k>z6DVaXgG+CS_QGtrl?je1>4>Q-(%xk`(2Kz3Xrv(R|ZAS-`Qb{WzK)4urN*d(`)F<0T!#vs=r2@-OoN;HO"
        b"8Mn~D*iJJJOXuN-x&T)Rh}L2UcAFHmx(?O_Mm}j}%Vfo&fMnUKY-<-Uyrma=3oob&h$oMcK(ATYv>r_<(o@cpv"
        b"UY4SuomBMiOX^eV%Kkh`?zE4!6YRSt66XH5X7vIOBl~yB;6JXqqnT$TI3yT9ZIX#qSfT~!LrsX@ym!}AA`I*gq"
        b"<U@j>4Wn)M=83hgHZ)pq;RyaNK?s?1G|um`wo{RQx()OJRg<0Ma1ZybW%}NX(>)guM4Clp3rHB(UM7#dxis1ux"
        b"BC^m)2@DAvCw3%wZBBx(waw`-zy*G=MasnHErYt^i5Co?-|3zG%4E$(h7B$?WFle$vj!4RYU)=rmq(xJzma4J5"
        b"S^PX*Xt#Zajfwa8_bN#RaR^Lm6CkR2U4o8S`5Xq?1;I<DsE&qk-EA|owrXLhVl0CUOLVgYzqwM3b@qQ~|V<%zb"
        b"EFTg#C_1^TLBdkZL~Jsm<SbapPL&7bBdq*3(XPS`@OE1{#<{1^*&I?%-*XgMoy{pZN<Nv2{<+wo@W0AdsQeeHC"
        b"|Q1$tk=&toUqPR31+-13o@X}XK+Koguj~$D*Eo(6n7{w3RJ@7dZ1!ggTUG^D2AQ9&=SQ?)Qh9^mDsz3ebUk`h`"
        b")pdAbD_&=8I<Z;_!tB4J{67n;L#7nd>Re(e4v1#*-HNl03ESKo%-FY#3KF7y*N89lJkjx`=%<6u3826smD_%a!"
        b"UDtF&BvM6U)V{|H4IkuP-}JZv#>lY1NhTR=FLQ3WeZPQf7~VTtCZLKOhYie09{fEvz0l;9JReiF;wWtbA?cCl-"
        b"QTB(^QbE8ETD{PG<Q7iEt+^bma6SK|^PdiyGPk~5a9ETTvC*IlA6UQ^1zQesjzFl=E+(&bBk7SjBr$!!L;A7G<"
        b";J<}Z?i?>qfo9Ol#sBz8aA=x<{zyGewET#iPeEx^HewGsOfz9MSM<;VG6pgc+H9aw(n*o_EfFWL!DQ170~NH`3"
        b"Uoi4gdpuS83~Qpaj53mEEGKtT-lJ7e)vdQ3*jN%hH;~zhQjs0C;=_#LF~Geq|;uEKyU_Gse*#>S?g#0s7V=vQq"
        b"^u7S@vWag04$~2>2*UbQ{*KBbU;EdPDz}WUp{5xXXQ{<wnb-Q^?@~Q)-I_hNgm--H}uuLv&trhKM{;o2;|yptA"
        b"_+BF9#u__Pk9Bzn=fWTuE(8e^qoZ4%hmvB+oL<S0an@lo)r;f<BXy<4bZZ<C{a$7}_<NayHS99Bl0E+34ZZ1pj"
        b"OAp632ASjR(ZD2Afw%ID6Jhg6!ab^wJc2K2F#lP+QCQ9Q&ya`66mB=v8t6b^WEzpchLxJsTO0S>-9;1^^>>Exp"
        b"B29%|Yxn&J>9C{f9cMtG(g|5nFG_m!i#&gZ^jr^xT1Q0<svYx;!{%}enk<tPo$~o}eNlwBQio1Qx7_#|i@nDTv"
        b"eGOH=#smDr>Hys4jrr$jj%99!pzx7*dh~)S2L#5K<Ps#MbbHiXeE~@KEF-OD&9T6pHE~SFM1kysUC}1A>fw|$E"
        b"{Fq(z$s&(jo06E(@nHm7Sg+?^Y)>{I-EX{S^X(@ah77|2RtG5+9q*JVI7R&N%HJu9tw#h#=8M@{Fk@i)DnGB{P"
        b"U5UQ3?4w3VNLKI>aS3!yB*0_Z`JtUT&Xq^4!B2HasrJt-yG-hNo51q&p1i|=kjDzwEBO7?LpBh%X=<TfdHlmQD"
        b"PxV;r9n^1Rj@6dw<$Jw1YP!dw9ZpqVDq=_DI(AVLvLcL_ku>5ZlJJaxj|HKw)jG!@KeSnvTUN2Hk6<b&_Ee|tN"
        b"7@%f>>U{J9)gZwkTtXLd;OCQ;JZN>#HW}Tk4K<*s0mXS!%qkV81>@v?tyKD!{e_{rs-~C(gMBm$Yt&>gswh3(V"
        b"{^k%l&HeX%BVOKZGlM_3`_TUR|^7-vlv^(pj$34fR~~}3`<LdYCJ~DbG1O7M~R;R<Jx9o)5y~fz;T}`2GIyV2V"
        b"NhO8A-xz?HNN8+($DG1*1Y2h7%j-p^cUfN2|-OlVKymh=JD9$mpWsA=02IW~A8Qpi>}WF37f3TZAvzjzX>^<Dp"
        b"fwAILSwVQs~mup4$MtT4SjJ2u)N2r(rdFC6R?$2)}yr7R7Epl%)x!CAC8ZP<ru%dn4U!&ZAAxioef27y=eAnb&"
        b"<6QVBQ6@yBurGYT=Zrk9Jwew)uCk2M09K?A4ZNz)((x#yd#7+F|0zp277^xi7u-=he`cN%p2}mP*I~DU<gxBru"
        b"T_w>3D{zYCEt?KOD9k3=gzC@1E3~Q2F5cZst5&|KVeBG3E*DCO?FfdlCYUA4<V#h+pR7T{cm{Of_bF}?!&X)r@"
        b";WTrKjHXhCa6RTHr0t9KuoM6;AJA*0EfFPtgyMQj>5=}W$th{RG5bOPn8A~DjG5h9&0A-pF9hW|KJWa(Y~Nhnn"
        b"WD=P~jeZseA9lUC#fHqaZ8*?pQWiHJH!}WplnIFYJRJl0Blca4X534ixW-t#fo1Xr8_T8$RXC<Y7kP&|7_*Y&|"
        b"1e2`>~nH?GPsn^c2!NYIsb;yqWx6(xWUSDda2o`G}X8#y+bm^jzfRWhqQ$$bT<9cVS=S8E|hm8n}IH|Et^Zqjf"
        b"`3S{MXcnSMl$7!gBwA#C@LmUZB^(xrc;HBuHA}r42SHm(lRiC7tPPdCx=egi+S?gt#ojRwZ#)%wLXKFU==Tzv0"
        b"IsZsTOrE@ZcDYR1pg3{Mky#MudW!jrH{1Fk*3|;x?P8&6Ko#JA0#hV!V6qJ&28=cs)-$6Vk^*{5^dVnLAPTcl7"
        b";_9_0@Y2+D;~m5EeQ|WrY&x9jy+@h-e%sCQKOdvRR+kxfvrajz$0dZ?26{VR+=C;d>?OTw-hi=GVcY#8Xpy;se"
        b"}sDBu*o0#d3B}%l2RiogR`10-%nlyeB=hmrn+)y<-mY3@cj+wkE~lQ0xwx+;|GPhJb^-ZvB0L6eSuF`KDmuU7t"
        b"oVr^|}RyFQu-U04R_?^w)x{$OsIc@3MEn@BgX2d53-rx{98_?k?mWW#n73j%03q<{mTegZB{KN*4C4<^J)QMnE"
        b"TJ%Eh+Rf+9Sg3Sb=-I+oEir}8n_rm%IO<z-u1{RaI0W37>gqBF80_28@4nJeqGg;Zx3{Yk|YMU|m!9i-J?-K90"
        b"1s}m6t0{wqtY?hOpsq%p-A*RuFu^<+GZ<*`VOm3!sG_WrBzlSqfV8B~OtOQSV@M(FY<>ZrLRBl<ojyt3N_swsK"
        b"MZ|MpNNn|M(O57(z3v$1|7R%B%nx`ZDmGW6%+u!B3WI*?<i7%yT}x?`4;3hqQKQaO2Nb4;0_VIqUL-i8vzju!*"
        b"V(LqzujLGP^I=akEWI8R}?*fJH9$2aEzF_PYr|5ky0x1#5c3vKb~a=n6>^@D`0~KvO5qI8g-n80NEn9&!v>mYX"
        b"k>xF}H#ifQ~OA~RP%UC`m#oSS%+;9y}qT0nvUmG9?f_@BuPT%XM}970v;5c@aMzl?|4x#CtTzWm~ekAH>F4)RA"
        b"*^}k83`}d#To*w~ie`;>^S4gXl^Ps<Z;_}6l26H|&I7Z`4kl7@E%Ow0EfSk%Q2Dn41a;m(hLpjM_IZf4;5C1lG"
        b"yLf)C_7e(y!KTWYA{EN_pQ~pllYW+kn0BE|`7@#N<<Im$mlud8T|Aprle9bq2p0YE;(>a*SYMpJe1uBpW>P-6V"
        b"0rSFA6ea!=yJK*QC_U<ttR|K06D50XH^_RJo|?ryIDNUsKI0Zfg#b|uOfTEll$L*K~4!hIu1hXUC38hDed(1S0"
        b"I0dFV5IdP1kFIpiOy6|M@{K%}ZpIfo_d{RZ8IjEDC<MHlaZLw;<=gSBwAI;K%oB=N7`0QE={wN?lW&>1h+!PYs"
        b"}%RS1wxJ)DWM?Vb`i`|+*X=g&p|R-EuNR`%cSTQ%`nwVuT+rYTDrWfJ6(l3-HqF(YpJCl~QA5tCRz%Ddpy&e=+"
        b"*7~V=9eQqx43C1iizX=@ze+Rr~!`PiR^JnGSOyFH`WkD5yYNx+gSg(f@wM|Ig<%<aIQxue6ley>kzZAgzWUC9>"
        b"FsAzQU*icN`&0Q7o-WIu%J1X*yy0XV)$$|utNA1LzwB3e<-!L0;VA!blz%wN|GtiLxp0}Pg*W(^*JVD(XEk5QX"
        b"Z@m%;=ce8rbNU"
    ),
    ((6, 4, 3, 3, 2, 0), 0, 768): (
        b"c-oy-O^@R?43%U%hv^~ngPaAXhdu2v(=#<)Iv1r05(MyK0U0Ugl$l+0|8XBl*-mC#U|PVIDT<=_@krTu=ff{mj"
        b"j_Sl_;pxTM6S8VWQ|W@hlkIh(*+;eie8_UxlDK<<O773K81$dGK1vbL?s7i9|K3nTsw|g#I`tzpcT40-}ewsZu"
        b"zJd&@O;o5kub(W|4*zQGLo)%~0c^Fk}|RQ50TAvsbQJln)rsh4dli@R}#*)^FXqV&KS>SciXBddq-nmd8T(QO2"
        b"+MbO=iI)Ky<=`YTjjO@CDNRy;6AoL^w)uUK#^T0wGE^-A7E)6}Up3|mo&4G3*RQ$+LwbGHvO>w#U%c0|>+;CBS"
        b"=Ew6B5?RrjW_SFs`(gBediwV((pY&Wy47#v*^<k0mNRBk2*oT9VBD|6wJvZgi1XjhOjso#SAXAJ-mWHTD9}ZYz"
        b"k@1JDq~=p)c#u42&2z}{Me{rw+$9X3AAGUY5#)@_k~Xn6;lp?)6pk?Bvl6nS-eoppH*z|x8~9I|!h~qYXZ|J%!"
        b"CQQAiwOsB8Bo##2CsYrvY8TC394>DHB$vfmXM|~ndK5sy?(@GE3-$Or~tv@`q37QaLtF&LmxiHAQ?b~q!|+|G3"
        b"IcOg@{UonF&+)$dWZL>5#&TmKWea(i=vcc}1EBLnjxn^*Jfu5cDg|g{fkI_+CD$Op;GG1fz-63Y1>eL{`Gn7vi"
        b"Bf@hPekk`*;N#_KFXb0j=rJkisBA`EFr-~eSYT3`er0IAEeYHq5@T2-YiL8Cc!y(-XcobeRoMuUcRF=cSE=!W^"
        b"T)VqYtq&unhJCGlRrbdTF<CTYEypuYW&(pS7P}qVn#1||-s1loWNx}QnT0JO%o*<C9#*&RUC@KlIq)C(ZG)*MF"
        b"W8oGe&gnk}>m;<%q2%3I7a4fk9+ik}oeh~g7L<)31cs`8ef;62C($);Ps;mU1vi1u{%|s6ak(*kClN|x7s`cD)"
        b"yJwn?jYmH9F>XsVz}3F3<98b5$vE)_VjWiQo90C|BVZ&$yQKjq!fED>fTc}m-vNwfVWbb12Y@e&$>58LwcUG0C"
        b"!H`<;X**PW9<vtbq#)CP=lgqJ7L8f0sdf$!S-gF7{>FJBWd@up_AqEqJFTGS)+~W9g)!w$_Y6f;W^FF1L*~=+Z"
        b"L%3*R*S5h`-4(8V&q$)!Bu>Qrww;ZSX^;>~9IOJHN}B;pz!M3mi_(&MO{vsuc5A}(TV7lx?FT3(U?LtBjH>M4Q"
        b"c5((Kf4A%4G5T|Al^xFI~cQbR%+D&JyuDAA<06>+<rM&^na=Y}`ou-~tOenrkN%7beGmmn6WgKJ$?G-&pHS`e4"
        b"?`tO4eQ934=|peX&DGBzGThp&o`Mjx7N-0?BwF2vHof^NT&CMUDAkl&42;JnQ^FLi>M1Vfbp9`YSywjx@9VXhU"
        b"8T0w5B^uvWN~UsLzL$FwkxKwfbjcJeiH&0_{jjA&3`%3%8JidiJ8%LCYQB-`2E+zzxM0*=Ghzn?rzbHU-{qo8$"
        b"84IcK"
    ),
    ((5, 5, 0, 0, -1, 0), 0, 0): (
        b"c-n1PZENH>5|(7k2c3h-e7G<BTZV=0EWHQ$6Y9Q^au7MKxYOVeR$;-DAx^@i|M5LlCA)ia3yxco<x<sCPrW!wD"
        b"{ZP;ZdO}UeYKVbOKZz|u(<FOs!hPOt(~hv-74#_A%xl~UQl113Qp;jsWwa6h^59gRcLtV9KCNLGU&??>~w1M6$"
        b"I8%S<En2P1DrsH$R>3w$%+b7~X}0>d^CvT2_3P2a0wmr=4-o!6luHOSSS*dF@GTt3!(iK||wd19n~;66NGI7U@"
        b"OXW}fun_#pdo%)RG*Ir~~gA4%6X;A&w8y{aC1_0ZUc&1_&4+td5so96s%23%0OY}HDKq1rsq8q_2eFZHwe6Tst"
        b"<c@hU$zG}75-_7#^Kf{WoV80`cVHM%?5Xe}UppbDZePb9r)#7>EV+&dDq7tL8Gegq?nh<n9)Mef2-44TRIMdnH"
        b"2|$}3-es+q+6?`2Sp^KLd%V~iH)K49nXo3XeWBMw4lEUdUU6*SFmTw7g@z=*_LjFoxLwc@mkYj;7z~;-JL46|i"
        b"F6~b0-paeS50+otJX5NLbzmWTU@q!5So$d!=Sff`<2p%YxY=x<&Kqv8c(d{rEym8*i>hiOL`C|5stu%UPV9Q+3"
        b"EpHHqtdI7{Zb{-;=w<%RO+x&#MrH_ka|!k%xWkX}Q;Z42>02fy9DCZ^1Wp#%pIQdkj`bK4!viYjx#SVR`!ug9b"
        b"eq@${}l#QTxwECI7_3m^^%x^b-kA|8Nor@<gRFv;N(UhEkT9*%g=WzlA5u6Ed0;e~zWh&L{o4v|YB!tV(`U6m+"
        b"K5smwzs=k{}+m+LjoQ4<5c{oCw=x`mUoui9E@O$GsO=ot<9OPFz6=Nv(g7cEca>}(FN1{1xID)_lou@GkYnjyS"
        b"W-{-MZn#vjb(#?Pd5(XR3(@-_2q5_p5AU;i6yJk-Aro<Y@ogZdB4yp&ERNH!>=Wk}s<57aRwv}Yx>8wW>=?In^"
        b"wHL_yW<s3;Ur4dZK0&R2-Q2Fu3w4@<*lwbx)Wq8#|DazGK<mC>Ah2IyZ0qQ>ptgzW3o)M9-&tDQ#$*)63$9)bF"
        b"gb=%Mx#B&S*@DaZ`r2B*O<<!bQ1(2gjug`^S_on?I)a13fXZk>zH2!K=CX-S~_1s{U7V5-sHhHj>5QYGNOEbQ_"
        b"tCz+JGxZ7goq_x`a86uV{(0NK%j)$M<6>R+0(kMf!CyTbRKLX|ntVybRwW@zzH)w}mv?Ign%SIqepTR~iBI9#~"
        b"2k&u-1Pb*1^Uze)-mJCU!LXy-rw(kuWxoHQ_RzH}@k1y;uBD=3f$7<ga@rhM;7=-5yYZ4sO)NS-P42BJD{BaDI"
        b"4^cGEizGTtaCFtK-m6X@I^q{>=sGr~>ncLzo!C4>ao`}`lJ)$UoV3?F5WU+%0trly0zs$8?$OAk^Q9Rep#X<ny"
        b"Cp$Io*HQ|@+JyOM_WePgVd+=n<qr}?hVX0>#;Bycoa~80#tnp)catNf)E`8!_JasXXr6S0ZmT>6KP+fDgl!>N}"
        b"72zzGzA`G&xVCVXDBDw}i&T!O7KSeagu+d?Ro=C-FGub%~5SsnFsnI=4ufy-@>DI0Fp4Q}4I+|I^P2Xr)ZdUP{"
        b"GFY4TEejTJxqq&Ou|I^dQ)n|`8rVjU8DFOegm#C^%kX{t0Irp2+I9Xk}qma^oEWAg--P6*}OAR<K&KNyjshyHK"
        b"v9g&@D0doK9I9eFpk)q?RK%D*hrC{w!x*(6=5haKl?};gJyTR>yVMiY}g%u~^gE(}2I~fWn36wxzHBy^|g~9a<"
        b"6-}qy;_qJ|>hT*|-d+k6ls7)mPW6cS%gfrAlGFE8oUqoH8ldqaRLIhNnH)k{t-?3FiNSzE7KVNj9*mE)4_C>56"
        b"dY7d6nb;YhM0aiEol({C-sqSyWrXtN-0~N1$&YrQK<>#J;)QeZcAP1NIu8&i&?)+G3cn;&%s!-&Dfif65=2sh&"
        b"jt8ef<@e=#e5iQovLDzxL}=_O^vS1wBLVbaNOwKSv1Z)k*%U-3_vJQilU|7d5l^g*-+nWK3C-sV})nl8>YBi!{"
        b"okk(79wx*q<3Qj$HBBp3H2lkz#>QZI=`ST!)oTw=eyMM)~rm9B^iHO?MisXGyTDII#8$0)2z%YY{9By8qlPlEx"
        b"eh=S(_y@&Qrsy%Z<m@sk&!_G&YFMMK%bCKT9e2dwec`43K0h$|&>)0A>PFjM^hn8StKU8j@zC{I9fIdmSL|UZG"
        b"k*3&nuM(<K&%T#hUbSND;Mz%6W<`%tz|{Uix2F1urd-J>`8jes=(eLqw)79xe@066I#I`_GWdw7Nra5cR2c%rQ"
        b"eAqCzfSy7ipzIro*h~V`YZ`E)8kY^<0bVVNfugKSeEwX&{1=}<*vm`ES1iyb<g}6H%OxM_6OZ?@q}DsU#BLBb0"
        b"g`GvQ(hpG!q2?u?lMgJdbaaRyNR=5&lHrayiHIkdbkGk;7~;zEQC?oJw*ezap(r0&E)sreV<SC%&D}A3XBab5`"
        b";lgqn3&|9XLr?(+qAT>q2<*R5Gc&QR-rNBW#rAKE<Ylx_KokPE{W-&79YYZms=S8K$l*%z!`Hg=+!kDfDJF519"
        b"KTYehBkQnKk=Is3REQ$yh^V*lj*iFDuI&f&eDNkk&!e6HUr9kkd2%YmG0YeP!+rEyGq`D}o!?!KAR;~PV1n{xt"
        b"#ME_jz9IoJ#!vjT`OE@+{72J#hMpf#ad0HJuJDBYGGW$Y^ZCb}kq;mR<3dEs1bEp`E2S?8^#1|(bWrs"
    ),
    ((6, 4, 0, 0, -2, 0), 0, 0): (
        b"c-q}sOLOB!lCHvob0mKd*f!-o%0Af#--_BUuwz&dVXzs2w!%=z#;`+>IBNdm`SMX9rB<)oGrO0K0Ev2LWo2gNt"
        b"6;3LNt(&ug8!!;54|p@s5+M!=geh5(G;jmr<dl!&S+%eX87|n{O2@vddX85!X;``lh1O6USiC`<V7yU3Nxxcy("
        b"-al4am-=EiY6!OsI@5yLM?-VtnO{t*))Rj-ZMQ2Gq7KE$lFNjk%tH04rLvq(-|=*1a>Wr%A1K?R?xN_T+#gVa-"
        b"Upu>pNR{ep+hushi+71EnrspUhG2A_s31e+{<;)zms)PZuxO-m5b1~gdjP4JNrE^`~&GVRmJKE2t{{A&~~(6H`"
        b"Ej}YH8WE#0)0Is$!iGvbXXU5+d8bos|0~&pzQCnN{DEhbfaV6;pR>y#S`XMtNkOS(iPj1t;(|!4%=%brf%u76F"
        b"E+SIQO)&xe=O&-XjxKJ{0a8!q^9l22?%TP!_)f=8cv>J}{8B=2iC^FPiHcu-33<_1{#k>4KJ7C&XizXS;HIzqv"
        b"j!gW11+ns{IiC9JP`a>{@s)$N+fVO=2!2N^qouJEly2oS*2x>q*awx1<R*>pS;iUYIy|1DnHtfN%av0P^_hn9*"
        b"-Oj8uF1L5r{>S-e-$NdcSzlx&M^zu}rq#7l2s3?detCFn)O)TIKnv(&w^cIzZQnyJq1b0ZAYt?g{YS8Zznd*ki"
        b"KU5WLEimJz#8-a5M#(ODNXtYBGMJKoTJ!qYII#(;h5dX{c9X6v<0j_9Pnqli6?jVmP~;L&D+M(5nE(a{}~ZXn<"
        b"{NmY)5+b2CLd!FwU99OnH<cSbWuM42~sQ`*c?t3&Mm^jEidRj21Fc(F7b-`R^*0jA0px%}!+k>P%4=Y6hU|8SE"
        b"k!!<?o%HL@=w4X!08gv|iFZX3oSBEyk-rA337fvhA1SSFzys*57cq0|bqcb98Tf~?T|Y5_6gVj_qHfQUNa*6M^"
        b"|X{wavq{ygEG1FCpE?x{4qUioQ}G!c&^(-gsyTC>f+fcC_jD_z55QT8#QXW$AgnVFCKDpL*r7CZVcVG^aq?PNG"
        b"naPs(n1?Q2r277R=uunG2Cm6sY&D)24;Pv-o@pk6rTtSeu^YlAHG2v|pQo4@Zf^c3<)fq%UQ20I?8LRTS9bnQ5"
        b"wIU(YI5cZXLMH%Yxc^OB3YUEX6w2<^wpey>(hHxdiQ*aS2ei>VI!73Pa~fPWrRye$gCvrxvARnC7>>2v;DD1){"
        b"nl3PAn4(D;JQnydn8KLCF!mhJl4Gl?Qf!y&6XY(n%kjEnm$K%=#9WQlXCim6Jq@?A(OlX<Dk~JC9u@=A!u+&X~"
        b"W!UI}2VmYGS$aCFkJKTXs0j<$w_Q;5*NQj+<ho4;;GS%TGqeL1SW$I@Q?uDzqTxv13Q@&9vwj4kuLMa(b_4yS>"
        b"SUVp9}s=}q-avpk(<J!iMjwPqqVBK`8<=D_brrqYui54lLe_{R_>LRsIpF>{<1AEqTux;M<08ungNg)=$?xO^h"
        b"uA0yd69&27S?9#538G&+|xnrzOqHo|-oFI2Zv8BL&hX;fZz3V@mx2s)-8gP(0Hwth-3d4rS7{M!W%7nszo3SFe"
        b"~&?BigHFfRWXXsx|70K&@x`bi;XV~Gm$xsQ9U5++$8xCPRI&|XEDojIVF{_-+<l0QOW72=HjG&?D(XzM2V$yAH"
        b"qvufDBZD7zEFgY`Kck0TpJk)AZM$tgWHr6}|3f`Mo71%3+idU1YcBm3q62*aw4O}SKU|7?Tt0zkdXnxfMvlio}"
        b"#;IYkTRA+I7U5+Z$G#U;z3$0j-5oDd<FBT*Yu;7EjmPAH`Q8w<G3kJr#@mNiG2l190L|$D?--3h1H4rIY1_QHC"
        b"f#7QbhS!%S#w0eQ{jN_+q53A_vY3T9vi{~ZCPDE2s;1t;+gVE+_B=RW%qpM2FHIVwNYmqK}<1elrTyWehH)DxH"
        b"90jw;!;LmRqR9Ye&*KJTzzM)X%-8_74P@{(L75G(ti9(F6A60h3E9f_3FM*l-lSQ1z`=orB8>alV2K%In-{t{@"
        b"JHZ&+RiT4NX(zjNL+BmqWs5s_k`Ei)P`JQPkG7^eZJnZd4z!_R?uM{8`(xQEW&iX<^cD_|OfJEYAHH728fxTQZ"
        b"87GTmaD;i>z5ll8{sE0ZkHVnldB)-Ayf%xGWCF1j~PtW+a8u>QJ1jief0EF7xp~GCSjI><B1{oyAFFW<<Pxjdr"
        b"a@wWJVN$_O3-<cU$;lN*vCH$(b-B8Lx-Bm*#2G|z0wtcc9H*Gco3xz27<Ba=6rTTX662Rs9MGDwyb#@eQ$cIt^"
        b"|8GWecbvsLTu-W=+iKl;6$3U_RU-Y!7Z6YKpzPV7QDEaFsPE2&)V-!2*kk0$2e#5GVpm8K%F9|vykZ&E1d^Pr|"
        b"9S`EIP$Q`MG9ImUnosSh<1t!~sCGB)wpHsFjHjG9OHbKM73PT3}E|byWu(y|UU367Pn!eI$92I2r<l@U#<vJ_H"
        b"dIw9!~1LTAH33hxdRPLudpm>7DW4x%7SakBLd{UN-lt`%U-adgc}G2>{t7DbtIOrs^%!+1kMG1@pnjVOwg&>sX"
        b"3Qia2kQT@f1zZm<jx8kn5=YEJ2)#Rc@h$N}45anRWfg31~Fkt00dv`tVAK|@q*U5PNw;a`prKmZrAnmDR56rV|"
        b"Qd`Ez@=MYcbnpo2T9Ygh(P~7K@oUw40+zQ+j&nNO^{j1g?ZbmKS!lSP)T$k`6tyR=Ea|-3zU5<Q>^~C!!L}c$t"
        b"CKE-U`!-XZsnKs3f)qek9EUF*c<-9s>9%o@)xfT4^+aa;)ry?{z&o^E@AY4HsO*T&EQ7alY|RNpMl8POH!DKkw"
        b"SpOKD|^hff8C?LZfI;Xa;#GHtg-pk(Hh$-7MM*niPz`^bF2V3Co`(kut-`Q5a?UKVn{nqQa~a!nk*iB&Lkch{#"
        b"`kVjl#d%x>8E1n)|*K-TrH)HoNIwo>Rk4{JsG;)!)38Bbr$TL7wQHPs=0_We(K<or*(KOioAzl#YWd*{d0RxHK"
        b"Bx49StX>DH&_!iG3vg-R}Ny|@?<wOX${D!I=UN6!4Jzm<m{3cocO{+r2wiQ`@Iq+|11NG>?MDZ1@eg4%0qaIZ8"
        b"o8l2ZFMnb_FK2(!o&U!GUfC8A_LZjms|UtyeVLqpM(zI?z>9>NO?KoFLgm&C&P<){Omk${1PXY2BtNl1$CeVE+"
        b"bvY(k=*rT4Dx6cxtR@oQgSC7+YGnl$WUrZ^4WErsNYQ9YDN(1(Ni8cy7cg+(;X|K9jl<-;Y|6U-auL5HTY#z#^"
        b"l|Og;SC$V<q1^PIOE93O?4sow8W!ZVh7-jZ+sqZDg~iMy$TGJGgp83<@1q=saK$NYIR(aG@wrS!oQ>G(^2dM#0"
        b"k6XK{y9zn@&c4M!-AdpX4(k9c@e*y&7~vPo7Oel;6r+Qxy}rY86UnJ#}zApvM#*8?{(3y9c*=Yd90sZVQfKzUl"
        b"eeqd89X4yO_&RELB5I4|>9A1F-hh^ji@Ew-iVi5d*OApENHs;=Hj<_H=5@~FW#u}i<k=ayd$J%KC-3(nVv32cC"
        b"<V6O`K_7QRDI7ub0SYXAqW*)YIC|J9!3Xc*FLzOz9U0~NQ<PcS3sJR>fhcD^Y8|&Vb<9(!q}DD<s!l%5G!#?Ny"
        b"kD|wcP`x{ZGHOW;qeo7f~Q~(yF_*S<VEGzH4FC82@&BCXq8ZZpS*Xrd~YmS8W@@Ltg9QtS@TR{W951j-t29y!n"
        b"8G?>THZcHL1Ljpo8P>=aL8O_o-Ia2a;2L85KI7yAh5yN4Y%N)}sq^T{Fee0b;nQC(Z(Ub!k{XG_OgdM$H3>t_Z"
        b"FU1X6hDC31<t91>I0OISiopj=s9pIj=*ISdSnx_Lz>sKuQKR;qo(qkzN1#fFO%zGY8lXuQgNql_FV#(J>IJ#C4"
        b"x6NlUt$rfp+_r$k*N!(?9>qOLR?(DTqeU+NISU*xkmr8}&xO1pEML@!CPwI+VMTM(l$SE`Uy5)ybTttZw{qrFd"
        b"tJC3u3hdZrkw|bDqt^%7U5lNSy}FL=Dc&T%v(uqaJ%hf~{S+6o%wFUXI`ui>?sTIbfo=`<>5*Jbp`%&ZohOfoR"
        b"euaF<bEQ(%BqX}#<Y`X_G?AFITCy9p@9-?4y?pigX&-?(}Qa24NzTeDAfOFoFi!!oCMi3slvfZLWRk<8E!=)n%"
        b"f7l=7-;n|2^uu9qT$ywUDN9q~cWhnNc)xHjbmD0z4}9*q7-YCP^C{#?`6Hi4i69f$7y8usj$EeX9w8)M*NU^9Y"
        b">hiJFn}2%6epX#QX%hhR^J&iIuael|HfwP>3S=Pov6doT<uZOPm<%+bak8#}63J?zbv)dra^b_mFcphIMv<|ya"
        b"h-=2>0Ae$CEp}iq`oEvJ`bcq-`v2Uj%JJ5l}c_t@=hjlNE(m_0CN+eNmILId1?5JB{HcpdYwbPg8b#1*NWfHB="
        b"P!FXfK5Eyqu18^za|-j599CqEJUJCaa7kd{)rA-v?XrL)abP2m1q6i$qfX2aWgmtbXr3}ud{ON<Gc_je<n-60u"
        b"aear70+ZQ<}zbdvPCh~CXHR0__E_TMKeEM&buCX&P#Psg$*>?@<pAB3k{XnO!Y@xtdw)zbv_#j|ICLU^GVjp4V"
        b"Pq;;+@xdCh1vPnRW9gHit>wv(+WV3fm}#G3Z5vXz|q(6SqDKvnA%fcD(jIEK9`+cM!BaISL>+90j*!Cxu<fYrb"
        b"I}U4mak0@=3JUIc~ZSFsuxD{-J%sEEUlr}b-hW-n5vdP)|CWwX4|yTy}{cX_g9qOkVw)xhWc7wMR|m@L4NaF6L"
        b"#$s2n2$&v1NV_pHlunVJx9tNKM_xpFoR(%<-SN>6Y5x^@Yi|=W4+iNoe>n4a5(Pp~9NOa(P+IE;T<^k%bKM>zT"
        b"aR!yJU9fc1(D@+3KAlbVB~uXcN=$kdrzu|=W(U;hj(tg+#9Jpl3#pRa(f-|#Xv0u<bX!$s;7mvSiuyri^&kgBb"
        b"fH{%lX1R>u~gaU-H9I*Ej;E)$R$#s^wB`oF-^bY)6IN#8>9Z58pHIzDVKE0zp;-)d7g^FlSXlXC}|jYS)Q(D@`"
        b"O``zTm2->e*S~lv7Ox+4b_R02q8=8V_A3e1f1rOsd}uLklSGBLERZN*OU)9o?Ps1X{%9bm=QA7DZ$PXhcTYtKn"
        b"xEkU^ScjG3CYZPkZ(q;GS$sVlu8)$iwT5-C20$z1a{OG$=Eyd5O`em&l9KhF(tX5(v;2<It~Wl4+T?@jxa(Y2!"
        b"W2G3cN;A^7mFC{}>&wPAEn&Z#&7+*?Myq=Z#iWJ13=NQg1{%4;pjF<W2^?*Z#?|^^%6^`&1236Uwa)nPtx~wnW"
        b"Qnk=;*yINCKF1?hk%fLP!3$&yQ!MD}TRu79yVJBPiiKX*I~TuvamQqHB)#y&AsOA4UY>4t7IrJDe_iRPHyi=Q`"
        b"|4@XyI6<08@X}in^Rt6L2In@B1l?O$#J3AAp3$pS8C;W#pa?Y_{+L9eqX0I&)MQ4UOI<#{S>cspWX5n-i$ZAk4"
        b"5r0v4eb-QiPdKJ--X)Z%$I~jUNyGe0ez??=O^88~Jd>On)}hANAuEz7|Fu!+B$i3s9ejU(#nR&%YN_d$6HT^M*"
        b"kFMv$gE+wg^f_-J0f;`7h0o%DMXyo&jkzBPM6*^=-1Z9ln)6vJN4{7q)&-<!!Bz8K=$pv=tX^SOR4FnRMGU;0S"
        b"l{Np<5pTD7x>t^y%-Pv`G;=^|}la~!=NwxpeYoXuu;;%XL{n+Jk!=1!eckvn$LBrv6d8vUy&{$lnom^kuk!1`<"
        b"FA2db`YZ)e8QV<C{A;|%ftp+xe!<xzF6x%<{z8^l@oipSwzAD+B>8g>vKzGXJg^u07}WoeyBe6zVE1Z;0$qan^"
        b"oA$p0mA!uIiumf!Ub|gynG-}H-vci#oH`-ST+0F{IZ&gpd<Xrp#2+a+y4cN_dn*Bb=kS9ZqG^ozmi}6;eR2&{Q"
        b"uqv+Gl#nlixLs-qa+EB}SE-1ZGv1)w50+f3m4k=fXFW><9A=M@dr1Pgle_o@p#hUTMm|dY~*#3&iElD$hLht5z"
        b"?=I#;&*jn-9|l&@{)<P`+^XbEv2e>)yv^~t7^JMDr*fl#O&IcrxFBB28N9Kmu#&gg~K#8i_%q08$;INNdDZ2p;"
        b"3<2v=kLtczda%Ao6%lNOQ^;kFdzs{&`ewe&U_kVv=HqZYBUz)mU"
    ),
    ((5, 4, 0, 0, -3, 0), 0, 0): (
        b"c-rk8Yj5MK(%9x-@g@8cZdH3f#7%pf6N#ghDn&vYDLUM2{_&j$_*FN~t2(<~qR7SuhGCeOnXxmGiM%K?8IP5Oe"
        b"_NQiC9$E%jm(XKlgX>Xm`v!r($GS|Wv!>Wy&GcCN)y-sK|=xI4I5mH<XH{RLF>cHKnrRD<tG9Mg<8rMg`zZ>G_"
        b"o71(OAnDa4?Sr(6V^0prPURhRV>-JX3d5Rdf;t=v`*tM6<~%;XQN*Y6CKbl~mMN)E_SzK%sHqzIn!eSbU>Fzu_"
        b"1-1gz!p$O{W&RboS9ZLx9Ii1lkG_S*n;O9;SlZ(6nmzV#*?u45&v)pP^#-KxnI(18?H;2}6wEknKMgJI)}8bf)"
        b"y@rO(^%^?%)Fy?@6<p>SD8_QJ%2j5W9W6_sgIj@LZh%aAyNsC)GNLTFTvEA0ocVN3Nqsy7<NUG|{H<tZ+H`lqm"
        b"GajBv(x=F5$NQ7wY5)PkwlE72+7e{+u{29T<xFh1Fu&q)flImqIWja~pPOY-mrt2^v^HziBXqK(;oR`js!<a=#"
        b"0V~(9W9XGkV^19+P3A77KAzsXyAX3#TdvS%sj6aBzH991^l@puj2LSl4Y-HaK;Ayp?XWzW<l_&kMt@O;IAazUd"
        b"CGoB|9V-IIOT5UCvZTYIut`Y_B-iQI+G-CuVvEAqJDb7(hoVq|iHJO;y~HXjcP>AXt8ZZw@Q8r68`z4CWC;7i<"
        b"{F??W9LEmf#q)ii^!KCW9fE-Gx5p#ii4#U6wetRQr#34oQ|vNbU5;kpHD@@gXvf6#JGo7|C(@YiV|P`^~D+{G3"
        b"tj97IJ0G!Vm9z3EC8v4&N!M6bT^-M86Doof?J8B=~abP@qmmsHJcOGRiu_nPNf)l*eBVZ%^b_gsj+c`#iQr6jn"
        b"KUqCtFG10IJJ*c{R;tr*{R<f@w@;&rKEhRiMchJweK{It_#DH?f^rCwexjkiCuyz*a2}B+E63<hO!6FJ-2@<l2"
        b"r}BY&1j9GNwm&nlrz=_V5Xg-PH@LrC9$GtR}6vZ9cY1_*nMx6391c#$c;FB-zlNLr)9jyGL~mq`#)2UCbFFL3K"
        b"C^*V3_&A<XwSH`UE#U#ri+%DK-)B4qE_;exJvD^VAtle>mrJCOSWpbGHwYeMn?U4#k&qDAFU?<&R*Ah<DtMNOb"
        b"&sW}K(eJ2H%Ce$Hg)XER6);RKLpPTgp#qO5WI$gIU<ZeX~dIp%yA9GzO5SFz5`b0+qz(+abv1BMGKO3}c+PdNs"
        b"dEoR`jyfBy)5`ctLr&4>G)x5wT<5K1)9x&9=c+uolGg6|o!?i}t{vssvrOdsgQ(>aFWnOZ?gin+QVoKxS^iuA#"
        b"x4p>sc*8=6ePPR=Fzg<8%S?=2P3Z5!dpaO^oS~?9I7z2PO<|ceV{u?Ckg^z&!&_7+%B71dSV6!4AiZ!VnzD(c<"
        b"_fsaRsHxmokAW;*buZcmWDyY@LC6sC~BO)4KW3*_m0DV6#<<CNDa0U{(2lj;M9<76ED7yGlqv(y!i_MHsr=q^3"
        b"3vqsY@X>4W%UCV<r=ZaE}HK-i()hbQwZ(8)lUrNEuE++L0)R3Jh>Thh8xftuU{25czXq*7-M-iz8=Ff#B}5YEQ"
        b"*wiHlqqE@%5=Sal=<2vdpj3OD_LQWGo@@m(8|7|;$fM7gcT)AERXZX8yXKOAB2gBUd^Mhyv3yaia{P2WCbZGiA"
        b"Js|_AVbri>-3<*n;;?nq22`EL7=QUB$^wE3<g5WicZc3Ojql#1SNbLiu6&6(#`v3W`UaXE?z6ITEF$&Keb(HkH"
        b"YbL`9G!*UU%QhViL^(_gx_g?Iy^w7S$^!t!ph2S`DxK14)kf5Q?sBOJv5vS_HBzcZvBh}^=Tv%rnR`fBfr_YeV"
        b"?}M*=&eQ28^GPT<SXC+!^I^leXvbZqV6w@Y|~*4_WW<qI3QkR_-ZgoP={8~6l}z*0{~h#a2E;(Rs%~G8SkSE(d"
        b"9pA3BT7tQfMq%Z5+~Z0x7!^l&`Wvd==UC;vx7F>o7NhVZi7faDptdD@7w?+{<7BD&~+DgS-~zeHX|VE-??Scwp"
        b"9b7#gz_Z;y-}TKQooHkVqoc`=@)0mE^6G~URcLNBi8{cY18-7R~Zu+oOCP+(Znxagl{N7KrPV}k?SdOWu2C>7b"
        b"JH(0=*nX@_f>GDaP>*G;0kpYOQqiyg#|89q>AN@Phj*_L1m^?4mfz!)use>!sEOaYsz~@J@KQx~gnp7~Sq^GlB"
        b"fB>bf&oHa)jj(;@ir8k3UwannN#@Zy{Rnn5`vFfAh`VkLJ-Z#~VZ(s6#Y4G5@vrl$6@Aa%FUw%rc-5DXo@f0c*"
        b"6dXy!9BZ^M<OFR*~X99HLknDbyws;KcSA&vg1OQKJZCfi`Ms4T?mGg5p-uzr?!~e9Ze;e-(VrbNPUCZ>p22E=G"
        b"SO2fw~rLx7JE@%BDuG;U+UZG|pYAp)X#C8M+X#cac#Q{B+v-ze_qEzji?C{qH${<w3<qtcpy4JNMbBR=o_ZGOO"
        b"!)rpLg$+VwNO;9@t|Ir&W|cf^a*TE#vzc($$;(m_t$rLHW3yb(c02+$cY%PkP~%>WWBop!<Nk*e_{XAoDwlC?Q"
        b"ulQh2oM8Hr#DN-$<<RkoWGZgf@fhV@{c<I4-*EO7Wlg&rNKWH9ME3MML@4ffW$vLqhzxN|gMNP2JX<ufBhH+OA"
        b"vjuBcNB5!Qr4BnsHjRq#ysslYRqVhGF-4e+(BR?&?$TFHV~U%3c;Mr}%*dm?SLxdJI<am_Vf?j1>nSPiYvxs@)"
        b"Sx7&DcR#U%2W8ILhJ!h%LM#2gBZ%gc+i&Kv0L=N5U?fnb<6i6f+H2bH=yXF75d_@Mtt&T3GletOlJcuLUoK-dP"
        b"R}6MK9F6f&Ueus8<Pp+BV(vV~9&CEC%4OiF5(BA?nBHaMMRBP<T%(+6BGCP6FbOMDtSfsQTs&iWHDLZDtl-#>2"
        b"I+7I&eGx(8j<pOa{b3InuF)EgB4Z*v0d#K!;PM7+g>NN1V(1uD9wlA`xfov!2N^keXZL)j13G%?1qil~|v!f?N"
        b"+_s+c%hheOR9a1%E+b-K}i181t)Yt_2i=A*KK7_z{x0AwHh?41f=PSKOqB_n@?~#1c!=k>2pK)`1A%!}Ar_WXV"
        b"3O+?IfAL>tnBVR_lFOq9>ej6VHBdLY^GOELh2B&4xN_Pp(I>E&c-~gGZZWje7zN_ednRA?J(B?+ruR%f|2>mrc"
        b"~h7vJ$9uqQxen^W=dhEyIEKf<4kmX!dD~|eZf0A#e8_c&xY1c%J^1>jIU$@2;R?pz!B@A*)}F-6&(&O(}sFOdF"
        b"{sL#)<l=T&M`h27O~)NRdX6amH{N2jF6l811O-Lm*TxLba9(wG{ra3}gKtCN_la"
    ),
    ((5, 3, 3, 3, -4, 0), 0, 0): (
        b"c-rk(!IFa@3<V{<>Id!gE4=J29`J;-*If6{HzHM_bivZ?_RyJ(A%TRKK%xpMWYa49=suWW8(6*8OpYy6=!xQ#T"
        b"oNkEU5APy=kObJ6Puc(|L-jH)vpJ7UmC#l)UYL$AERzYl#MoxMknf3G%AuK(RyT4M5cqLZgV{_G3y%a7O`h?ES"
        b"%Qyv`a1yG+$;YXX1yP2Bu3w_EaRKo+M4B;hve8otPpqGi^7fnR3fiK1Ope#^VmI4p-lIxD^gwDGhapUgZG1Lgz"
        b"9a*J{-*VpTF)WF@y-yfY;ZgCzgtsQg~EsE}8+v-<p-`!PNJevmyqT87gzZbnI?$cI=^>iJrR$3m&e8o;p+j=Ha"
        b"cN4&aiIV$}6&j!c)(_on}{k!A8Ovithc90qGXF?1hdT@+wr_0a*J_D0u>-0K=w0WdRJBbwAK@s_m7%ebextni0"
        b"@-gjT0u;Ly_$@BATV*umFn$2EQVb3"
    ),
    ((5, 4, 0, 0, -4, 0), 0, 0): (
        b"c-mD|%Z}SH3>0NkSNnq;16yDH5lmY7BsanKVqgIkL4!T`(qHb7lCvowQ?e*NW+=*$Bj2=+i;R8Gx*+i)gwIED6"
        b"iyWVIovr^ZLz>wm;>|SU}gKIa^?!Hj}W91o|;x9LJ<Q7rigK`4o%5*D!)#0v_&jNnfy8CnO&f1>W?TYI)7$}$o"
        b"*X1Asj+Bioxc=Hw!#B%L3&Y@wbx3*19{*FhBgM7wX=gj$pkO+lBm3MJ!w(Gz&nSmTJ@W?8dR3!xup+0N9MNyt<"
        b"fyW<|(El3b>Jw<AuZO?nIqCtIQahT-Vuu~0B_Yh8@hT(_BidCNpeW1C81%@RzI&&?%3EI}~>qM>|d7w^B%n1pT"
        b"`XQzjkZ`h@jvXTx3vY~5)>tRm?(EGcc-cbq3yPl%;M$77Gd(g639r>>c4ExFTr$j6aAe_)Dt|m>7hb0(!7!1G`"
        b"{5fm-Td+*>7Q*~hZduwtaMWBrbVrjkmNfi5sX|Ml<RF7joyh9vY9U<`ms4}m{7^#By%oBeOVXmIP+-j63t3hV%"
        b"Xs(S75%MN#64@GV18)KVJLQ2xjM=bY!#wbrD<K?=tz5e=v7Ean2#+mE0VBLYm}qaQ>h?L6iZN1ly@4Zv0S%_rV"
        b"&fq#$Mn_FJevo*^e<r?V#vRv4dIac;f!0i#+awWb{&`mm2_FnLa-|-MS8)9y@8ZPH3ajBzn2Jt{+}H64%~9i{V"
        b"s8;$XGQ&#O`20Pct51z<Sopc})eTR=bu1mAq<)6&28)<tQv!UCZZkMdr^@f=yvQ&P)R)IKvtFhA_*|272~gXy5"
        b"e>3>_fym|"
    ),
    ((5, 3, 0, 0, -5, 0), 0, 0): (
        b"c-lpd!3_W*2n5Bu^@{~@9ngdi3$gRVRbyfZj>AflB$l5yL0GLS*z{<Mk@^>hl#Xa_5YHXeHf@+F$bv`f5qA{6U"
        b"4@Y=Z|Xzg1t#~CF(|hwyPOOc*9o{z)Yv|*djvqKQGeNw5ib"
    ),
}


class ReducedArm:
    def __init__(self, t, d, q, m, k, e):
        self.t = t
        self.d = d
        self.q = q
        self.extra = e
        self.m = m
        self.k = k

    @lru_cache(maxsize=50000)
    def bounds(self, z, x, y, r, full=False):
        a = low(self.q, x, y)
        b = high(self.q, x, y)
        f = max(-r, low(self.t, z, a))
        g = min(r, high(self.t, z, b))
        c, s, v = point(944)
        C, D = self.d
        L = 0
        if f > 0:
            h = min((c * u + s * w) * (z * u + a * w) // (n * n) for u, w, n in self.t)
            L = max(0, h * C * (v + c) // (2 * v * v * S))
        if not full:
            return 0, L
        M = high(self.t, c * S, s * S) // v + 1

        def upper(k):
            A, B = tangent(k, (f + g) // 2, r)
            V = max(0, A * r + B * g)
            beta = max(1, V * S // max(M, 1))
            X = max(
                0,
                A * r
                + high(self.t, v * z * B + beta * c, v * b * B + beta * s) // v
                + 1,
            )
            j = min(M * V // S + 1, X * X // (4 * beta) + 1)
            return D * (v + c) * j // (2 * v * S * S) + 1

        return 0, L, 0, upper(self.m - 2), upper(self.m - 3), upper(self.m - 4)


@lru_cache(maxsize=1024)
def reduced(t, d, q, m, k, e):
    return ReducedArm(t, d, q, m, k, e)


def skip74(b, beta):
    if not beta:
        return drop12((7, 4, 0, 0, 2, 0), b, 944, 3)
    a = point(b[0][0])
    c, s, v = point(944)
    return b[1][0] + b[3][0] >= 2 * P or a[0] * c + a[1] * s <= 0


SECT74 = SECT11 + [(0, t, 0, 25) for t in range(-1, 6)]


def check74(b, idx, beta):
    t, u, r, s, q = [(point(i), point(l)) for i, l in b]
    i, l = b[-1]
    left = reduced if beta else third
    r = (S * b[2][0] // (2 * P), S * b[2][1] // (2 * P) if beta else limit12(b, 944, 3))
    if 0 <= idx < len(DIR11):
        return supportX(left(t, r, q, 7, 0, 2), arm(u, s, q, 4, 0, 2), [DIR11[idx]])
    ref, tilt, which, n = SECT74[idx - len(DIR11)]
    d = (8 * (i + l) + P // 2) // P
    dd = [d, 0, d + d // 2, 2, d + 1][which]
    zero = (point(0), point(0))
    opp = (double(i), double(l))
    A = left(t, r, q if not ref else zero if ref > 0 else opp, 7, 0, 2)
    B = arm(u, s, q if not ref else opp if ref > 0 else zero, 4, 0, 2)
    return testX(A, B, dd, n=n, tilt=tilt)


def replay74(data):
    c, s, v = point(944)
    l, r, n = point(1664)
    if (
        min(l, c * P - s * 944) <= 0
        or l * l * v * v * (P * P + 944**2) > n * n * (c * P - s * 944) ** 2
    ):
        raise ArithmeticError("angle threshold")

    def rec(b, beta):
        if skip74(b, beta):
            return
        x = next(data)
        if x < 5:
            for child in children(b, x):
                rec(child, beta)
        elif not check74(b, x - 5, beta):
            raise ArithmeticError("unproved 7+4 branch")

    rec(((0, 1664),) + BOX[1:], False)
    rec(((1664, 2 * P),) + BOX[1:], True)
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


def replay47(data):
    spec = (4, 7, 0, 0, 2, 0)

    def rec(b):
        if drop12(spec, b, 580, 3):
            return
        x = next(data)
        if x < 5:
            for child in children(b, x):
                rec(child)
        elif not check12(spec, b, x - 5, 580, 3):
            raise ArithmeticError("unproved 4+7 branch")

    rec((BOX[0], (944, 2 * P)) + BOX[2:])
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


def verify_cut12():
    replay12((6, 5, 0, 0, 2, 0), 0, 672, 3, read12(LOW12[65]))
    replay12((5, 6, 0, 0, 2, 0), 0, 672, 3, read12(LOW12[56]))
    replay47(read12(LOW12[47]))
    replay74(read12(LOW12[74]))


LOW12 = {
    65: (
        b"c-n1Q+iu)A5+$k2gYz)^yx)=uF!ms`fM4<nlwnGlwYo*K-GGc>)i74J5w*S3`s1xrMXHtE0CtO{$YQZrb?PFel"
        b"{Q(fKIp<+WOY#%)X@gN1r6b8t-7?-ZTT+_mbSbsu<$}(*R?FddQ)fhH=<bQ8&z0YZ7o0UEQTLO8mz6V?|ATZM+"
        b"-|V{G8p?SXgFbu6o-W>Sxc?)OPBbo1$b^g#&w8L^d7$xx}f}*sW<*J1Cl7#1}L=3^ez*k~vMwp59Gd*5#^gRO@"
        b"2b<;pqw<Eh-DEwI#D?Sj&d9&@gqG~Uq<W?`N-A9)__HsRqw!d1K!YYt4<Ido|%t&w+h`uY{Jd)4M!MzXV8;Tk_"
        b"4L)576Rjun0&7I*_^lPkFy6-g>V_zqYTK9v4)K~=W*L3Xjb%6S6z|o%(QGs@?w}!{HM;GVj&8$q>@d#b0jf*D{"
        b"6)%>VyLE?TrGxaGX&@(zLN?9>7P_)5LXid?*=E*jv&;O>(0`Wi7QQVeWLTfs93-iod1{&Ll!HOf6Fn1Zj1Ag^J"
        b"x_AHG?;GUMMsl$_Q+iC6`eD)fq8(WAmyQF`SkfjY(W!cfG*^bZ}ERmY!5t)IaN9c4Ij1f2lITOMZ<wLrNaH==r"
        b"mikmC~hwUVa;2OU*6)G&uF-NIQFU2iBN$mrDa%e2Hdv!KO%$o8sa_aaE-I*04qztywLuKa-)?=0kQ9?L51=hPG"
        b"VmjrqD!pY>=qpqACwuu@vgKbVkS6xr8;CYqPj-4xiUCMp}~#fB9pLr*lP9`(s==}Po>W21JlU`|;S+})kw-G~F"
        b"xZ{p^2)N!(mt+_mjB=0h&vPtr$w>5G6!nZl|PZD~Z(%_7?fVS|1czx?k*V1sG-Q?<$_PZo0l#s$@L?ZlLLN*Ll"
        b"`q9*u-jZzk%$9l@RNn&0AO$<T@qLY>HseHl^uw5^J<GV~KnD8O(ghYJU&#euRQ;K6jxL1mqb~o57s6Ot>(^KM8"
        b"ArbLYm%{npwYRc=VhF>(VGqZjB*9&TJ;Uq^THTTr`_E$nA?J8*t@sv2k}^z0(D1`APJ_!1mDriHl3m{b2l(~i@"
        b"lO35HOUhe9<%R_umD?U9^Q;9i*=7OF}nl_O-CdW8^{f)CwBcBsTuhW*Q(}48Fa+wW=f?AESU<)sqoix>l$pz>5"
        b"f(-S8f)L3M;qZSTO{8?JK0wy>f8J%b19<r+rLmP|OcUx{hL-+3$hgAB8XR2UkW93KZ@<P+Ita!ZJZuA3MJ*<IA"
        b"xO;49l16{6g9Y6^JaT?Cx`$kg_H4mKu;NxQ4o9{xM4>Ts0cyGX;myt&7fGvm~bj?5^vacP3XCT|~d(7|*=p6=$"
        b"brLEL5ImuxZo`uz)nCDy?A6817g0t$W)W~>S}$<#ia8MIALJm=ynREBuy3fx?jf^tpr0w|$c3YBm;jtD32unsO"
        b"Aca}@7VOoMUeH=)!7;Eb|?0e<Tms?pZ(mfQK4f$hc_o$v6GwmQ_aFzpqIN=!4&qS2O$LEk=dB7$R;|O07oKC7P"
        b"il#=jl3y^Ygf;z8Bh_8WRG8PPhr-h(ok{6W(!to9!z+{zHRdGVEd|doV{QlJXG3o?CfiSu)3!+swcKNnx*=nLG"
        b"QvIQ=9CIc>A&vqCL04tu&LSAUWMG)-efj5MXwb0czVZ2m66O*}iSy$Mt5c5rd$vj(B<R5;+I4RILUfhNp&ISou"
        b"y4$dx6n|FFt+-0?hhlSIYUBiJqYvojgk4J)CwuvDrBgtrBjADBss~Sx2dUl)`oQB0)o5v%$VroAgNUWeMb6gbz"
        b"vEjfh9S+9<Z<(KSm?o&k=t2=z56~bqq@O`v?fBha9003pt3J1pMV~CBiQx@d8CfY|4TYtxeuqjMf_A1plR-^vE"
        b"^_{x0^~|plBeiP36cS4J)Nv~*m*c(LfkAwu$g(Qc_O2S?KId3)5zcgCQNS7lSHL*hn--$W$8-j8wrQ3k^9O5H}"
        b"|3v?kIz#3kL`<u9A>g<QAM3N>yUA9)=<AKpRJMrtpYjBS6FzCVex1kY{GUTjyhmfszKUBwEt+wl3LOYw_TpsMD"
        b"8{Pn4Hei?<nnPeBy#{X!DFa)S(3KaH$Xo^g?Vi&+LI9k<9jq`4`Jj~sOAO<niw+tn4vadmkPzGNv$2ZzGrEFOV"
        b"1NvS^Cm|C#mko-F<c!6-H*|VKMaa;<S?IiSnBh3Nd`eUn~sKFTt23q~`UA9)dVai?3p*%cOORYk7e7l3^rcGrc"
        b"Sio|mIz|8<N1+o;LX7f1w!SF^_4YXNdz18K&;xOj?l>`EF6{=d5Ky(Gd8QOE;9v)w7n!2s8~CL%EuD;rRG?ZVp"
        b"*j_VYee&|ixE2yabR67rkabhwhu9(*icGxTKnz$m4j{<7v^pBQ2<HG5DY^<C$F1cEQ~_a>}$SZqo#~DdKYsqQP"
        b"RC-@5<59>9iH+xaIvk#|QcS*R%v7=GNZl>SUD{X3mb3(OleUoWJt4K6+Y0;~%Do^y^KZud+63Zbb?w7Rf#R$3W"
        b"G_`;Dztgr@IBSi9)sds@A0U)w0<dqd}Xz`4;I30d>;ej!bMm|vXGKE;re1DmlH^>Ly;2gffS_2YBRVi0BT4}{2"
        b"r;AuZ1itF)uKuT8ksY`95-&@h2WWl!m#l=S)t~eP#>k?<MyTq#(bqFGm3E5#(C5a|%^64>@xaA0|^J)nKIA%)k"
        b"Ii8G7lkLw-Ss<cP`4p-ZD;^nS(qB*c>GP3Cpw&9@qMlR>XU8e?tyt?2iw=vev-&G5foreWS2?%9k|VogBxyx7S"
        b"M29<^{XQ{LsP0`Mtwih%1_mMcBrEHm7mB_RlLXhd&NJ0TX!VM5pb-LdwwS1rpLEl(p1hzFX#u^7^Oh@zbKQkmy"
        b"!)>PEJ3_18|Sb<wIIkn=d$!wzo(Ydw4)3wl}qstaejNmX)@_+$~2xnsS^MN{M8!C67(%-dlmR_U4v(k*#wz>P;"
        b"y)9+~(6CY1jDN*s$gpUu_P@5Kt}GtPe{Wwj$>aW7DjJ*?_AKp&vQ_mf0ow<wdG#4u+zCM<e*_$PTOW4GG`HaGw"
        b"opTL3_ZT*^mCyLus_J5O3rv*p61mw5L$UVUZ|3JT>@|;6w`F06mM?lgkhO8bTt6jo(I^-5+KQ371BTJ`<qTY+f"
        b"X+QQ$CC87FocI-65xpV@n01tc$()@v`z+tTC5%&ht7a6ab__fFJq2C!TL<Nx#gr!4k{pX>%-~Rbtd$6`J62{@("
        b"*Qc&`Uw3$W_wFka*mu&@xCBsj-6)&Sdw($wT)?n1lAp{@*yt99@|A5mTSu7%H^tdki;(KPVuT{T+p0#>8b!m-<"
        b"hbFbYhOto)ARNKF4Ij2E9kt(t%nRn5twkV+_-k<cB^UWx4DW(qj^)OhTEGCPW<1XRR2|w+nJnfPBMI$82I;6mK"
        b"&Az>G{W@`;pS7UOizDutF8O4Ew_<HVWd9!Tom89`^(j0Q<s!+BGRSb?cS3QGsph`|kn{Kr@nd!<cY;l*Cb<J9I"
        b"RyBQb9E&;-Z{l0jw=<>GwqQ~L#(MSKs?*GBEv-H-iA^^E<d$wFe0+8WIMn?1QZNIW1I``vfBc9w^iU-8`+=9Y9"
        b"Teqs;#%PL^e6lGc&*}~6>|$MnnV{x9H(%rwH$CQ!n$AlBbuTmf$i_MB5Ur-}Eyo}Hl8$Dl#VYK04mqYI2$90-="
        b"({!96Z5%)GQ9X@jz7<tXQ49M=O6hI^@>trD)$5${VG_R^@1XPOpv?_5Zs#xh}t2EaIy#<@=1~ruCq`|Ng{cM>>"
        b"f!oZ7+qGqkrrr1*D_9!EhXl%v1M68*5OHlj-R#?BUV&<g)AGsQLkuICT`)pnLd)dXmjJ!imKcU{MTsXhlDeM;;"
        b"cBGTNHL8hUznSi)n8W1eEpTvY9_azi*cH0HG6EpCGRPpr}eNNY}kp2$oticR^%5VG6TUvwL{j72jge+v@LHiay"
        b"w6y9KU5CG?($oq4lNC3jirISgA@FVmer^q?QB0-{`hFdb)xkDw_WmY+EK*YW<-f?Y%>-?c%>L`+gS$dsaLb-jQ"
        b"C38SU%QTKlDfG~xSqL*VVVLC?LLxG$<AEp9deSCbVUQ9*mcLJxQ-|{{Jmcd62ZV<MFFO2?njlvA{+)10YP_6?S"
        b"=T~m=&=;G_A?Zm4@8EDx)i)1C+}QFXhM*h&z@^Ol8#RduTvn87-CvZjLbvwilS>F5QCoPhE$1>co0&bqzYqFrD"
        b"LN<AL|${#4-RI(|J)U5r{qR7(i3R%*8-27?rO++tko(Pgsb?Jf>?UQY}IGs#e;f61Mt)#b?+FvUanLB`XUPmpT"
        b"5dma|urPqioHm<YwI^M|H$VTPlCn2%&!^(8&j?@N(V#5>25OfADbjFwAAu;$*yf=2W*J(;}}Z-qv`)F66FfQEi"
        b"uD>)l*V-=F`SS1K9jfUglKOBJ{Ds`w<ai@+>wohigQT0!AJHb1FFt<t-5YM6_4zT;HQIbp$Jv#{3!;(1MI8)Q<"
        b"YLsj^-e=vZhJiXXW%z`DNez$;#KeG`C4c3V{jS%anK!C<DY#hkoqSdNj!SxnFD9<#Z@nGG-}v5}^}Mbpq-b4<P"
        b"YuPn&_c5c{${}y5dIKBy5rgurMCl@@`eguUX^@kD?gQyMCm?pRun&d|Fj^)?=Ip86<(N*vEfczaHq!0UsS2D%J"
        b"s$CA*u&5&{QzBV)M=|B~U0-<xst;1TUNu;Vx9%@b`#~&ZVTwMOJ<y_xOeX%SFi_?Ddx~U;aUieklG6wfO@>"
    ),
    56: (
        b"c-q}sQE%Hg5+*6h56Q#*p~XG8fL$Oj-q*c{WrB*you!D5Z9qn@42o5ni<_eMKfZ5fNZC%BT(?buyDL;nB8S7_a"
        b"5(eLC`v1BvONA26I{3*<0_ssFo|=x;;nen@EjX6$?~Jgkvu4Ubfk~0nrJlr3Fb-2F)rK&xQZtY-!9~jvMF|I+b"
        b"xgp2TT0z=ui{*MVC<F!4Zu+(kIO6$XfmZ7rf$SV?hNz4Gld;+p#{zKRq=3JhI2si2Ib^(AMm9d3_+fX){+Fmz_"
        b"CC?ee<L@{2Zqk6G~QvfMeIkt6_>b4-SZTsi9uhGnjex{Jd89+zm3L|8qsNnCACc)91gsBjzUVx6m^47*iMtWMN"
        b"uAO@P6t<_UB)4j5^Fde1}%jIPrTVAm?LuNh-f%Tw|U9X9$)y5K|vC{#vhY<RWI{BbZ_^m8MX+&m`;$5Yh5F5_("
        b"YAwqwOI#o>nK+4r8P;3swYogVt<mM0hJsM08J5GMA2H=c1QKLSR80s>L|jjqr~yBS3<7Sw+3AUPEVni925m+yT"
        b"5`(aCn^j-8{QmjlXf%u;jX!1ZC;W#__1@mt+{G->m1oZi<w|mMLCEHnkmu++d!7nFaNNj>cp65^ifrbTGVBIns"
        b"pOr6%{Ovg=U&98cSmv)|KTSStXIqwV7u$7kK-5Y|NOmwcO!0na`OeO`?rIH_NL?2y@$B5v6PdB;ox~Z0M{f=tr"
        b"c*#<-5fKjYUZy3^eXq&lp1xM{OUnX8pvtw5;PYyC;uU74$@3@<pNp)~yRC!Em`qYT-H9=wI2C=AxaH%!eIJ`Qg"
        b"OFh<Ned;^;tJYhVD4J|j6e=T-SUCu5}eR}vxQ}NA&k?&cJ3%4U&k6!n?k8wSEEq<86_b%)Dzk69fb-RAWh1&qv"
        b"qt|`0Qup3#@xu)MPnT6ZJzyMM<ptijZuh#{{U!D!7u0-BK8nunMXj!N-HFq3<Z&%|e0hRLtKr$uEgspCH`W&tG"
        b"+m82gT|WPTHSeeyy*DoxgUXKPcSX9{VYZUOVOR5TpPoPBbV29LABNMC&RHswKTeKJRdZuu4To)>AJ>kqCZa1K|"
        b"ENW&MJq{^qy8b(bh(6;UrQEMt}<H{Ad)TRMV)PNV+~g<~iN5%%}0-MUz^zMgXCrb_xc^Svx8c1{R&LQbFu_cW4"
        b"LP9z5|Bl+N<H<-MPQ+YB4eB07CbHqep!5z(wSHiamHB^1Z(x{pcBt)*D17k8R@Fb!gL$FCjz&|c1I^f`x7Z~{8"
        b"9S8H`>ZoGSYyNa=aI@{fjh9D8YNbw%ZT5!O2EelB!NXYg}4(B3yL^5{HZJy$+r5LChK{<830~rw9^E!M4OeF)R"
        b"P(~&mL|&r0y<#91RnMaU0WfJc%jX+xt<UESKjw7bW@y|2)DDya4RQtvv)tPh;?W^bm=N0a+<3+NUYhfgCtsQ+D"
        b"YLmUjWpbtHOn|(Dt^cR2J+pAbP%jD{t7)1YMafM3{-eO_#x*3kmg*=<Xg|Tt1H8(CG#}@5>u6g5<_`IY_DYexd"
        b"6u%nNu5Fgi_4Vo-q=1dezAWQs-?5F5;Hetv0L7t;}uaZwT$)&?0VH*%;$KnU)mnZf?v?*#=<C^0YGPDAu){E!T"
        b"-+8$O10wS!Ik6Sq!ab?1|%LOtgMR9(f#FqFGP__3;YM-YP7p+9~!;CKhg<s5X(y~!)a;AB{|0NUy@E|ezM=884"
        b"tOWFua2s+CNMVF_-3>F`P2{I%EbR|gsis9#{2A}!`2CUOT^-Mf1A2$iA=eSb_H`o*UK&n75Y3t5Po`PP=vLZ3V"
        b"X*nofst}y)rM#B%K}y*sl)y@sh#c{E>9(@h$ono`Pdx#7O7D=`I!f-q_hcy9t{ypkkH+VbG$%(UZq!RP2s4uW8"
        b"@H2_6M0a7oL~iZl%J@Rk))|YHnO8pJ{lE$o(t|roXk_hJEz}YD80e#lPL$3BU|$iM$$uOi#jFAjt5VE(-SulH7"
        b"I>)SpmdT^~o$QHN;O``8}<i)7UXh0luR;X1=5y(bwN3>76+Btd2-Q*OK;AJ)o65?gW!Plfm@4$XJiZ<3Y+rzQ3"
        b">%Gn?^SJ^qyv99(_6Ga9S$F=sX3G{s<tx@0ce$df8<UBlg_DcRAQYDq7ZysX!7e%u#tX3r?ay-mrUEp4QjF&M`"
        b"1ha1InWU`!_HXP5lS+hmJo=R5wh1<@TF@)0ul$XLGZL?|2kWKNyRA1P_)#nn|XY(b?zo@E0Jgw+LUuhmPq?@Mr"
        b"Y_f+3P&O5=T&*iyY{ErFtNzT7C9Qic%g&Zx_?E8&T}Xh-<UDJJAM+^xmJ)OhP*bd6!z4?V|6TSjfe<sz><F~vY"
        b"m01K(o#hk#7Ib(M}xRwMF}RW-leW}*%KX@H_N()oFPzkhP&@E^>n&#?v~7*XPd5pPO>T1Xs4fyM0|u$N4l*kWj"
        b"8kHHC`f=7(yS=-kMG_Hhm4GG#s&BN6-mGFvAd{!q!2hTFaC+a$3_=2v*Z6hs3FE<4I%>5@JmvtWBK}93R(uT}N"
        b"wVD7s#EitA1~uyUyKleXyt+-xCJa|K968$7pE9pQSD;v8Q<#|^`ho3anr6f7@**)AC(EEcqfwKo@l!i$d)W&)0"
        b"0W|teB_bz8I!>vAo&$(=f-9D<V5J0h#cIb-*1?pDpW<lNqJTJ0EuKr=w%$hq+J`_2T1^nG?GZP;}AlNZ(z0JEB"
        b"0Lg8xx>?6;vV&^QTxN`5&L)CQPmnXfzZ4Q5&koN2!l@1pEUl{E<4jE(W4qV{QKG3{Alf++F}v)j^pp4S&ZehM5"
        b"-RQfrQC{{&!e=&20s_fzT?-vF-_p|1sLDuYUb#o7MkdmI~T-yvEiwBnr_C=T*~7@9M2b8O3@$-{Ya{~;tVX#*5"
        b"XI1wlatYySS3JWt30!G_U1$82d>n$CFEuwkb+(Uiapw=?wd%gG+J(%YCibSe?Vp&o{IRF89r?^8LZz@QSF`W_N"
        b"m>_Z)KDAAe89wP?yKc`o<dIQ<j_E(!r~hm>CYUEJY*&-Ni#50!ctNg=%|q@G^II2~o5)=?ID9qoA`s--<Bgm(N"
        b"Nkz0U27)A-|+}2LTlTN;7(9!vZBq7OoO??#PyH+yGdO?t#H<WjcP-j}wP*y8ZZ%i>S%R^lCkhel^ArVTvM|d2+"
        b"&BGfe7B+9vpw9ytGT<TM&7k}&e&qB?<g6$SI6d9d@o<#ZI_7CGK9;Mc9qdwBk^T>I^_M~ozNe13mzQ4i%XLais"
        b"Zar(wXC$Sl}%o?5Jw44EKc;9Ny<TMtGn2l6AHDjU3D~^mD7S97Toq4xEF7{h+YdvoU?p;n9Wn|Xs@B|>qoHMV("
        b"_Xu>cNdS;zoTcR*VSf5I-D(KePo@wj=#8>Ic53qD<0Zwa2i=F4r*w#QD+n;D5f@S-;Gn`iaHP!D}w7etB8dGs`"
        b"-J-KmaN-}kW+a(8>-IG%tRMU4$0!-79a&6U@i4S7of5sM4eU8Hb32cDrJ9|2!rejLfj$KC_)%sRn4Am}zT8d38"
        b"I1osrjxq9RUK-7#Kc>Y!1Inxmm@nC5Q9%N^$jAFIKOWSp7#pTbAf@;JoJ8qqc^|&rpfnu45=AnWU1w$`UFXQ0&"
        b"kOF7~G4X-Je~)-1G!n8;uk5w&?ntxU?nGjh{z>^TB5(kR*^IU7Nvl!}qv8}7!>F=1S2O+bBdZRY$K%JOY|j$T("
        b"@F*6$B;jxVw?7HIUD}oCP{;Bwy{K-dq)~YlP3kWvEr2gO4qfl%iCU;amKh=<YBNMK4Mx=44}oh@P_?!=e1|}x}"
        b"<Sjv?H08zy{VVk@_H?Gi8K0=vZIbRQS<%<}5n{IzEG)$tO<)_KuF$tzJ>zt$<Qk7@>G=7TJA*q%~pO_yyd;bO`"
        b"WuSxdHv?k<78{O*oT62P*%o6)R<P1%_`xOTDSJFv(2*(_G~I=3=pi)2o>@hCyZ_hJEaDQrim(pf>JT*gl}LPGJ"
        b"1?&7Cho|Mm-T3B8pEwAH`yXk8$S4Uvqt?Y*1N8;FPpRCmTWVv0+2(+wPUD`GhZGBR}Zozzf?+;*p*Ac~xbjcKc"
        b"K2MQl6J3ZPUnfTpiy-9+Exos?JZROH7k~8-6|;>8j&_{Qv6Zj1w`a^R7)k@XPcV;&(Hw#&A8x75i(cr_eImSuW"
        b"UgexVOojCjy@MF{_ZP&s3lMip{2>KxvJVSGLI!$5`@^5g1#$lD!{j0vZtd$E-&dokvcYXsQrewey%oL=AY~Ne0"
        b"SiX$*l~$<io*%86Ls2HF&RVpWuNLJcajOW}0t7vJ{OqtgYtU_F^!GPv?5uY<U2VR&y@>UcT(3OZ$eo681(*bAB"
        b"UPYO1Q<vR!*in;A~y1gje)t*3jq(dxT8!czHj2V+aXg$H@ab{XP%%n$SBmV9j)?UAeNp6l2-TPle{-%)In`I4$"
        b"SpJOgv!|yp;W&Jcz!P;`sy{{uDe<WXeNEIo8q(5-sFD}yA$-&_-8OBys@@4$pfUFE2s4C+!=l9WAA=MSPbS|D="
        b"I!-=s{H`9upL5vDNebJ5DO(Dew7`B$97HvarlLZA>F9G+{9qD8aM0^yWAy0&1T9y^d!w_$?TTvQNC<Ye_|H{u-"
        b"Olcw#DU%^*((XA*6z-Ml7fCKpA2!b+B}spWN6(Fwf0<Y{K26n%q=SmBxOQ?3~WQZ3Hm8d<E_kYk{zANmm<1_!R"
        b"a2#ibDo_bVW=V)j@`NR^U47ANr<2|4@80Vevyu?K4adMcwuM2d*y@7C(jQGkSF|slai+JXk3|^N>O6+Y{EZmiV"
        b"ER%%Z3U<f@rjbsCCaen?x@;7P;2rm8`lv>cSh;RldEx99eSJ$K)0NUk_ZT0A<?Vq*GAhE#n`HQ&rIjt)<m?Q~g"
        b"11Q+<LsHskIcu&Pse+aUUsyH2#TrlS|efa09{oh?qp8SpF@9}R-pZ%zy_P-VFQ>vH$)>OUp=b`&d4=B0gyZ<OF"
        b"-d?ddVtQKhsJQWDu1BP=vVb2?Wlc|O9_8In=6Xc>{c$079-N0=+xMKh!B;r$+KPVzcA1)b"
    ),
    47: (
        b"c-rk<-EZQ$63++pVf(uO(Mm`6@toIv8j$R+v`HIUuGAyWhVu|Ml;uj@|M<>_lQ;oFprNJIQi$Wk9)HdJY;4ci^"
        b"SvPS2lZR7@iI=syXUiJ0{J(*j6>cSFXQM}Na8|@(O+{|R8LiomLx8u7@WX(OyTkzFXPZ_t?@EW!+S)OS4!r>io"
        b"@*}5AiZi!^_R5KM(n4J@V`8A>XV=2Zs(09UMA1bZ}TaIy`iE=<v|tp~FKrJnXd?vm=t2IyiK2coO^o<J6;ogTv"
        b"5=op9Lm^r4f$9+K$X911VvG`zi)<0VO4NHIR__)saljB`YkS4yT6ApS*g_ZK5y@yLL9HRPN1=-|-7p@TyQhYk*"
        b"lM~8<F4;>ylJal;IhKCLg9UMA1bZ}TaR$yo(wWTKc^Jlz_L*B1=8K(ylXOfKrs^c0j<21ZIkT{cU(C3-Z7~*A|"
        b"hWAs4AU%=klAY@gL3$$d$qA4XASXaC5FpnDISFzSbaq|Pj`jFg6(EpoK$VTcYe)c-c=%xA11A-qA3tiJV4K*$*"
        b"65Tk7~ath-bP5)bW5$r>raRN#c9;zfABI+4<ybc8!gqL@G=g6{(_fr8r~jAoJlr13CLB4AU%;ev+P_s0dfN51n"
        b"30<<hmdyK~92P7vu!!!UTx_WJLTJ@vRrZi4V&}6s%1aqO1B6w^NgOK{0ZFszX|s>rQ;~EsUW~{JT?-aSAerCqr"
        b"L0B0zoW2j0JW3|z3bV4jCrwv%+8Zy-mVY*tDf5}Hmi$YfGc%MC<Xlo))lo**%F(33%U3zEG&j)m4_5<GwBC{IB"
        b"3KY`~U0S8mN(||*YktE&712<3tAvDOtiy_Kjhpt6<YDk_*LNnONZ2L5rKyBI`00UuuDL^cr;5;A)HsP?D4A@bm"
        b"NRoRyz704qylaOWFcaS$4K>gJqLk6D7&8Hu<jDq8lvsfBi@&^y1*PY<fKjmV0K%WZ4&p(9D>A?_L_1}0A~e~lP"
        b"=<NgWN;$cn|fu*%ZGs>0+0mH6#XZ0Sb#Y~XW&7At)m0!)7}#j!48yoPsM<$A=?H_^<l~G<v9ym3LJt-@X$mT3x"
        b"g`6Pjq`|(5G@DZ%m2S7#~6%lRq4D{*h9QF?14S%u4j)L4cK*jc}|ZZb4Vvf}I%jQryb-SFy5?3mBM`ja(@=8GN"
        b"=sHZV(7a5YH;_VfH1B{xsFMiZ{D?<}bUn1!^s_Z^=wS>Sf#Fx;ZgSi!g7lYuuwQrHN9j&H=7!u&2|8_-9D$nO!"
        b"Mn*r<-c1%#hbYbB{SQvI-XOeIiU{eF1*k0TMoG_a<xrP`giFt&sJv|7ggO#yD)R3pOWKKvG*?{@Li~_jp)iZA#"
        b"j5GQ`2+0*FbxR%eAok1~9VA@6MFVMsVm;wxHRnO2cqGJT>`Q#g6Q;ZjNl3JxB_UO}kthsvQ#{<ut9#_6<c7ac0"
        b"@#XlBfmem!CcoxtkD4rrNrjy)C30;l%7&z(1ADBOb4qwzn715smyzmF^Zl_Pz*Uw=NSA(rGqGPO7U)+zuV^Tw)"
        b"wkl{!Z)3!QnfH!>G?<(BE;rvOFs54+`}wK%uTD!aLpYF?%@xZk;pA?Ff0$3}5Aj7wIbUxscv7pBr_9v6z<D9D<"
        b"!kF_dxMD}pJ@tEn6>Du&*ghPLX8)7YMb7B4z7e$gdO5+`x1Wdbeq6r&f(qE_m3!#LIO9+AwpaSu;Sl#BX|UMfv"
        b"{!7h!UQ$wSaBV=@I&%UaPyfp!$tOsdhP$m;DQHfzv3<Ru5od~RK)>W%E+1T~okW?%DqrOVjOQGmjLGKsc=KPq>"
        b"YZ>!`UwVEdR2X@{j;E>$76D~MAlsCz70cDUq(;o)r^?!Yhv9zBgK(L1e)C1J7-@fw>C8u?E#g$M)hbviVc3c_u"
        b"nyBIN;+3Op`i>J<f^f-o*H2>&Ry9S4p#QqqNo8o6g7whe1;kUaEcnQq35)r&Osl|%QsWh;CEoQPLXFFoluo_A8"
        b"W_Eg#(I3!(s*TPU?=>7bKX>fSQ%j^JC|RVAd)?Lc{f4=~+khvIq6@Yv4W{uI1(RI@-dtKiXI}E<ZlS$f&XZ<5L"
        b"(%$1x%7WI`COL3Zdx91WsPMbidoK^?T<b7B^(EWj!wLs=_exB|VudE(t#<qT_~*b#2|O3NaYommivvg{ecBXSl"
        b"#+*OMwH^J|l)C)T3<#p$(?NF^sj^Kd|IYFBqUNOj%I4h1J@%Uy%O?lGZ%-5%eTSQX~fSMk8AfkmHW%0ne*wVNT"
        b"R@8tPXqJXE^{E_N0k8jIb+Q1$4X-SDSl>6&%;f?`x&D%bW|;(T`~mmkv}U13p512mX^~TUnFeOvaiMvs244>5T"
        b"Jb>PPVqowhK|!Q`+)nCRgHwIlUUoH=<PQ5uk8-@)i(9V6_KZEXY#uek=4NJ5sTPSJ(|qEJw_6AjSTTKQr;`@8~"
        b"!D#5r}KtR?mPnGdGiJ`9i(z6a7u)sfU*{=aao(ea*xpjIgCof3iJ4ueJ^gA|{3ebabrV)Y@+DbhA3r(zBwLSks"
        b"d6DpH#jXU&92#Hx#2D?>O<ceJ@`YxAh)siMnt2=*z;Zb!AM=1Vf3`Wd7gN!hIzm9i!sW>og5SVDTKxVy3iF->{"
        b"KN&aq|u8<N>8>T~@B7r-8$jyVhm2`Lf&>O&^>?5{3hwLTJH}?|10TlLM1P6nc1cSO<fNtCNYN;(8nv5=z$-8Y}"
        b"zHAtT-7pA$4y{LbDy171Iy`j4LN_e@0K-Dk7?|o;2Sl&2JwXCHKs&M+&FYlEM+1^9d~h@x9dX2P3_C_p@Zy1*M"
        b"DYSco&&rK@F}t^0SbU2eVqM+F4C!DJo&SA*yR*k+)i$%*y6@rPO-%)wm3NKbIW#Y>4cDTesHK;i=nNZ=i1tN?%"
        b"?o)z@bx-aaibvhHhx+u+R++Pc(z{25_e9N$4U8T^|z_-Z4Hklzq31iB4FIa`@P+PJ6f}8G0vhRG-y)7m#CT`Ng"
        b"mj8ONQJ=#Hs!$5i!wOjVmM%Ms^8ZD{a-rE~~iOQ+u~z~NcwUvQ4o3ObW)*n;yT*rl>)bcTX8SOW4uHz<@D%iuo"
        b"Q#{=)~?m!_BQ|fDS4q$r<uV_nnuu|?kL)THbj^bQ83fj^jV{IK*h#j{f_E*ss{QA&P{p`8h;F~1KfiAR5;F|>J"
        b"o6Y*L1G{5wOhVqNAhE%oBRp(GkiH=~gpCoZ39(m<*at+zDA#{DZBKU^jXTciB93!fojMb$rYCPmte8N`H}7@yl"
        b"M520Nce>n3BUYri?(PF$*Z>H(<*tzw?hP_9A-xc@Zm~DofV&>j=|h{ey#&>9l+Ul0BX}lNkJerw_Y>Q80(%uBo"
        b"4#Yo|ET@5}a?{Sv)!buup*28%N@qLsYsSdr}^yVvaol+l2qOKu^g=OjaC#62=cfIDHDIKJZ?4|5k_3&q#PCgm1"
        b"O~%zsHk{Y@HW${rmoLQPiw`Rt17#DH6wV|=C)37Q|XV*2qG>Ze7qv!`(U?-(zyOEH7ko^0j+mzg=3154}6`ryo"
        b"v<suc^pxKI&4*=Fb-(J^d;fQ0J`Z*khH^;wrQJU+s5}2}LI9vx~J~o2RN12gt!4o0VV9GU5t7(O~r*ir_hAk(q"
        b"P&l7Yk??g+Iwpf@&TYR4!to;f+s_u#*vJ6PbUw13KgE3I-XtDOpXh7}43+We5?P4($TVKXxftdwp$D;`#s_X>W"
        b"K=DILG^|>CoGPR@xj>G!pEdM=OP^EeDkoVe-9{8tezb6NcmrImd6W}E~yBjGXdkEcifl)(rnjFTAUv2SLQ*Q;~"
        b"$^TbsBReEV0lz*AJF>u`vA`S8K*({fStJ%aS(jQfN6NhIKI{8mnO7ttD#V{S}n@uZJWy#>6-+NyU;~V_=P~YVv"
        b"6##uzHSi1m>A2sWmY@`scRrIgUiRq*`G)FymmyyGwBLk%3D!R~U13RvupJmm9%Q<*=>_+1SC6CE^yt&qr}HAO^"
        b"D<-cUUORV*kg#;<&yfPLlVA@DME>fp;=B$olZJIYGyGw6l{%=wN;#TDsQ`=m_15eD%zPqh0$}(ZA!hFP5V_#uo"
        b"i{8JnWz&@P{#_@Qf#&71ZlGD0rPOS!HdJF>4R$d<%OzojHfO@+`7&7kBP23KL%0#PFj88KblqyLL@&L|!fNzb%"
        b"tSL$6)q}!(V1k&j278qbZ)Y;Tp}wPP8{vsin7HL(l-0fX=&eCijf{cbhIG^qc-!<Vi#%U8T0hY>;g&EHaosDE>"
        b"Uy7dB!fZi8A-ep3<OAo`1~?Mp=$^VJdj;%}2qWh?^Uz3XZCHhjUhIhn*X5iVtG18p~Q6+v?icXahM<4{whQv(`"
        b"~)+B%i0us4Y>z*w(_n2&-YXq^J~?%Zb~CqMcbaA%JEh2W|abJ$u^3`NPz;ti3wS43SgwBFD`m-hx)sZS=&)v-K"
        b"q=ggcvmIoecBB>{HaFu>U(&I<p8WP0hNFgXYk04zvsDNx<-P5doF)ro)1M~Y>bpct`9sCC6wc5F~Y-6t2C?t>g"
        b"N}b5`p87Ynn}o7SlmrH5#Jw`D7jw149SAdF)?)KY!HA7a%70ar{$cl})Ws!!!iR9(DD!%u=W3uvHMYc2V6eo8p"
        b"Pto=#TYO0Y7>x><$;*#^k-s{Q*ADI*!IX$wntW)%d8BURY6o0q*mRk_&#G;9Ti5&*em9^XG)Bgr95LWAB{HV-i"
        b"%T1(xRDIVw{cAtGd2q%O0@dutShz$iQZhx6DrC_>D5e{#;u@{w+WL8<p9>k)9a?s^L%_TE>#3AsC^nh6guZ#5e"
        b"2luv*#@{YA;E!;)83bY-IRH|(K?zUQp*IV%GfY-QkGY-&C~>jI}TU(!ifI<UarL2Ru!<}YqwXVsZJxClj#i_l9"
        b"eiG3i<yBI}|z4~FDgrx%ubi%x{I2GnqS-ogolWLLl^NIF7p2gPSwtbJUx8;{_Z?nCZZ<||rTbsYF(l&}>61e2e"
        b"n5W-Ra29)Pj^9|&=VleYUA<w_SG#3pOY^r?+D1`K0!K`U@$JBg5EEzke<bmPuK"
    ),
    74: (
        b"c-rlK+m72twkU7v*X|FZ0<@p?cs`(LbWz?AB?ZY0pd15jbkIA&*l>`DRrLAXv+h--)V4Fp%<O{`qb=Twby>A)-"
        b"D|NbS5;lER`|b!GrVZ3Rk2##z`dqw3p#9yP24oDx+_+$+%#2y<K4Qc;Avkr`+ZNvPN$}a%gT+_sW^qE8Vl!6-|"
        b"+i2y!XF0o3+*%?x31*w^>)%0JK=YUfu9X+4s^s*I&7F)fat_*AD)wb+N9?aa<SJZ7SG9OZeQ4MPIwpHO^rlP9?"
        b"wNj&Rj_ycmkwwNG&3;YM{++ziwV*AbwOJ+`nf_Fmpyd2X*+!@s7whZ}eN0ypKL!VylO$q23V*ou3Cn+{rOeKBx"
        b"FzNka=baLnU#^9@AfG(_t1nDpUT!vvlKtVIZx~%X%TyEBKNH=J{wEM*{6t~d8U0vSAy8$N&fKc3EdnMHgWo~`p"
        b"pw;5>v1sX~=nL=Z-KQt)xWnhrGwJrzQ{lUc9??Ch-s2sF<4sM~R#-6|7MJi&-BZ^P4*)dIOADd;q4<I7$16vb)"
        b"?=%WYrIvDYitmv`0d*g!G1rsI7h29cN`1Gsu-cfX{0ynK=WRVH63w68Z6Rdk@9rn20gt-gMrIXN1Q)bml4YH$R"
        b"FWwW5c7-%!W1y$oXPm=<A4w;pq|*1g_PW!No-iY7}PAL*+79oVF)EiT>$Y^<SC|st11V0g3?2Vl}p9bK4R^*W-"
        b"rU@i4g)96I>p)&_=2UHZ`z0O?tU2t-8$E9h>a$ave_Zs><bbh~N3-_W7DEpBf&jOuN(Y3YYvfpxp0#l%2>sdk9"
        b"&Z3BxOZ|v5MJ3#F_IN8B^Z11wBZnYU{6&h%{0j|6p9X@tc%;80K8#awJ2IcO`JNPkDx8XL{+ylN->)82MM$Q)("
        b"kDg$b^cKwvg6ru?4vWh#JSLz5jacIk5Xj<YtrznLcB)-{;@{cDXC5(n&<Z=@;dR~jM0N?%XT%amQ+Hyh_BdtdL"
        b"sgvW(+O|WwCU=sBQHiLi}Bd-qJBhNa&W-rm{8ZWQosEc4zc-r6=Naq$ir{HZQv&Sl}(I%N<^wIfB2zn9v`6;R!"
        b"YlVR=s<NojBG&-Dq+9CVE}m*l?gm;qG@{8jEnl$0k<q-$TJiEGX!FD0&_wkPx8w$mVdU2V{510{XIV#xtCp%LC"
        b"k&q74;>{vG<}l)zYzBUF1&tL~nD?%`IYIF2=M?%=F=g*U2VJp!sXyAz>4;Ut|D>pQ$(6>n>36jsLA91cKjXEoa"
        b"+;Kx+o0sApF=M%M69S&IG9T3M8K7`Sn&(aW7PWAu#YlTbcuDQFrvl9YK0I)?QnlQyU6(hp_5oQA*N0^i*Bk<gO"
        b"2lKc64koymO>niGx@<17J|bIjs69<3ObstFDH8~>aPB<(>0};h1`$R2@&>?<l0dc$Y2xVAzqt5#;hn0t#oM<H%"
        b"^y!7%*+}NH${tU@fA+g32wAE2w_@<H}LQJ67(;xKF`#-1@hcpBN)twzn)+eD<X<O8<7~cS7;@YKp~n;kdXu;Rf"
        b"Q7z5}Xn-ZLf~Uf03m8`PA>`UrPHBIO8obNaTv{7C4lR-Qd5t{JQC=$8w_#(QOFZWfCf5R)q+5Rj~=M{MJMZHh0"
        b"3q^c}4PZtP0ntWEX(_Zy}lR9uDA7U~E>GK$v0pYk*;m2iaXOn7o}bI$tygOiV|?_V<gEJc&5L8^}&gp)CyD$Y4"
        b"g144B2EbG^A-_D+3J)^NTyd6Um-;*55GAL*ZN$50jn;0V81F8fA55%H?Yw2SI2B|=OFKQ1kp0^oi=}~p+&q(ZQ"
        b"qHw54?Ma_%_J?L)JwKE5cR%uaKb@G817;>J3<MRqaLl+cj{+Zu=6mA8$fJo52jasglCO~+607x0o=1DP(zj#fk"
        b"cR{Nj!_Od@vorBw@_z5hQVw;1UbQG=|Dm$Hi4&}l@}N%DV~py%(TZ-GXkLB`$s0LqYQ3q3<7U#ee>N+D3G2E0{"
        b"22X9q`6?#9mC?1@!=^{mrF{;N^!<7kS59QYh<w-<G*vjk1p+3BnxM7<Dd(H^b%l2wi0;_bN64a$s>Pd;~O#xy}"
        b"Z)1m&W`kfGNgDraG;bq~6`D$xkR{fY2|#F`#BT3-q#_2nLi0l!e_C-^h54~wV{y07+o5CR$J&ZIq$uBra<4^iC"
        b"jRm(+&d}@fgkQj4MiU|>2AZb9Zpqzu6Zd+AbawKuT)g%fcHhuRVppz8{gg}5@ghhm@j61Octl1K_5T3}KQ>7w9"
        b"fC4C0;mzL~77D!~iFO5gFz|vL-ZycO=RScLG`PnL9nxRwXGw7fT~D;hq=@-1X_Q}~fUl&&&y@OI+GB-k0chkT_"
        b"aZ&ogEWQOeEq`@Bn=Z9of(ZtS_U10OO*|vLGR!X1WnTV;bKqn->X-EYA7$C7&k_ub7;yLM@6nP5HS>JcZHd#=!"
        b"ewB17O>)zcN#-ej<7L)RN4LXokipsW~8v1MF(uTEPFe>ZjtTpJ0^&zK&>(KqTAk;D<zYYUzwWZFWlYc0P;!BH1"
        b"yZf*n)<9oX&Q4^N<$R<v40`{&|0thsx{nd`&Bo#eD{$LBKdBcCjn0g+XrlMcvZP}&%PA`7<DIih4_ZHWv$TE!?"
        b"U3I20IM<kaDIyh``NL#(!#!^iWR2^Zuk3@U@BqX>21dy)1w}wV&==}&c-bwdIVh1J4ECd<^UI=1$l0Iy?579b="
        b"J=aB{RNvMJ9}1!yVWf&jnnfZ6@b(e@8Xo0VEGf*`w*``eEpek%Thzv;RQtTKj)sCZC(sq4=%ex-z!<&x-lHm%P"
        b"1<ibS@C`I5uYn-sg40efTt&X_v6P(7~AwgHBf#%R=@oQlq>`+_fhp6VZg{C|NeKGZK}vmADYR}mDrwzhyILY8B"
        b"y?We<PTWh;j7rOb_t!^E0FN4j<F2C(=uKf#dpRH5jj-pGo-OyKr)F1*0<Y7G{9N7qC)m6JI%JBp|JyJ&0M31u>"
        b"L!`o8+P`1xnK*u!BDP4D-#Y<2BnUwdA-RuA<fUDkVC%ex&9r$Ks^Mq?rr5F7x;sNL^tqBVWv;Hkp{YU;Rz3u1c"
        b"pY~=7Jbo_jFClMtN2h#P=hY{ENvtUBs><*xP@8A#QE~YS8H{2ZQrW*u!eLoaJV+9sNX%^LUg(S-e5G||`@P5ZV"
        b"Ca4kg%VZB|vs0?#*I#)a@@lHXL5LPwCB%G-{l_t$k-C{#9oiz5f*82!7wsL%g0EgR)vMxF%Oq|`?-e{C9NCBi*"
        b"~#s?U!z3Q!$Ilch!nF0)-~{rU3LjI{w!K~u>zT7FNalKF6eN&+>y8)l<Y9xpj9N`sfa_VE|8+L8`w3xiK5R-z|"
        b"3398?JXQ;7GM;Wfub92M2#Fzn)Ga7xoB%-4322Sb7=r;m{(GcDvm`prBa>aIe>`LM@vNn3<hSM%g@@?*wY2;lK"
        b">EIE6Gr`9wjxgRB!Owx*eZqu4{aFNmi*?hTy}G$}i>OvxKmyuquI`%~{`Qz{~8O9EiKlPAXH5Sfv*G1QpIC2G!"
        b"m0?rZ6K)}h3QIS;$DYQ`B2ye&V;Ju0sR1Hd^0rdj>ZJ5V6<5b_G>^Pz|k>wn0Y{8$La1CK2N1vGF5qTpEZmA>r"
        b"<p-=3c`g2MMbK$J97VFC=F|t`@O5An$X>XUpw2uBfN)$w{o&%+Y*|o6vQLkX4a~`JPizH~0g37~<f>Citj7yOA"
        b"s9w7e|BO#L)H2fs@CmIcAC_Bf5njIeL5A+Of&;T$JfQ{4ljDq*pRVQ#jDpv{~F&1BwVl8No+gyYq*J)HD5xdtX"
        b"UGKl0%ODafp}l5-pkaaIzD7JsAf46<ZtwDcRyw)D_lP0XcYs>*XJr0DBhRwd8cq$n1*e=Zwb@Q=9R)+KmB6a+="
        b"A618VLju`-eE$y9*6NcfTxQ8dN3VL0V>3zLW6fGU12GdA8RiKoI!KNEWfZsMxvbGhgxVn0(V$3&RB%<K2uw$wZ"
        b"=U2%~HoC@j>5tUa-=sgKvY?-UM7PPxTxZ(&jU=S_79i+yj9tjxRL_6gYC5dqZudAFc5LhiJ@;H~!Yu857GD$Qi"
        b"60=D%I+4<0tz<OG=`?2SEA-IDs^p9y(6S%5Mb|bSS{(wzaD_A)+ocm!cyEg(*8(9xO3V1FTUg{|q}A?0&AV20X"
        b"T7O&u-1$9ol#R#nUR*pAo6b`QomQiz(W1ss}CRG#xzw#OPFMdI(-aDqGs9`*^PQ+x))=TkKvi;s)}jKZ+j6-Yq"
        b"HhMtS)79WL-TYNZ4<9@Ez3-54TAlf6Vmp0Z3#Mg-U{mji<?n`N$64%ofW!D!{X!>38QGh4w0V&cp%~Jc$a7$*^"
        b"G(t+D(OSpIkj*)6v_;{7AFhZQeGG?HugVs(L^J>SB0zvtU}p$p=Cwob?*pUJ=V9%M@*9nfla8%54Q{b4C{A;k7"
        b"f&XN#|(kIHjgIFI?6yC8sfdcG6WUEOQxLuErNjM;}7K;Xa1ts2!MFnVJ%|rm7W-DzV(eb%AuNnb^CW}l6*z8Fy"
        b"wdeE52Np=ByWA!|+JS_7ZX6ITrN$(d^au2+VZ~0xZ~zJQ7uMW?rC)@H3F$*+eMKn>4g`Q<utCEMyQ1e>)5QRP+"
        b"Ny93fB;C%1`f6nXxmU^$44pwPpk|JSlW6oB2|xWKokLUiEk~ERWCAM>Wq+IsE)5$g5OcqD1@y|*nGPbhxhx1tj"
        b"*Rv7G?=-3+!{KIXO4OJR-a<+7e(M^s}iGv!w_N5S5R;-3HRjOOu*rD!&rZ9JLhfBEN*!a+?e_W7b)>Tq?9U-E5"
        b"gSH&AC~>e-?WJnWS&m)b$gwq($hJJRX`{(w5&2s3&{h3q`Ke1J|@5X~({DU2)%yIsT6PF5pZDQjJK{hEZHcDEL"
        b"(e@GSLd&&>AvXOBJR1@G=g|)^r&FF+u(;yyyt(V33d^+m#6~q12ibK7io>y(NZ&^3w1pp9##kb`|y${IGi+#df"
        b"j3=mBIKY2s65kj5ecL{(Cj#+`$eWzhXIjVS^O@j`chfCA#gm3LmTOw`ju)XTcccTBT9OLvcD(_(XO(uR%XlZtW"
        b"H8b}^nk%CvqUN|FW~eL7u9^>a+ORq1hTC6$Rf68m<;Chu$(PnTEVE|>s#frI*}0C7Jgwqr7ETqN{tx5bRaDV95"
        b"@`gu)**EG#X$>bpZ$;_(BIJO=|nqf*hf@k+6`k&CpD)b$~>b;K#(nc0R0OIV_cURM=S$W}RN$7e)Z!r<Ggv`5s"
        b"PC``yo_Lo^F4NfoXB(G6uLiaj_sAqJK_+o(R2{XI2iO`?Zn-*Ch7@SaXvb)Vd~ZFzq`>%`8XeBg%s7Hi_etgqP"
        b"YxXJAcCC_F%7>+))8=jr#SFgmRP)Y&9(Os(+gtd{8u>}&+CPbDZroFRld6x^CcNXl`H$)S}eZB96MzpZXR|E!m"
        b"&}z9?MgdermDTegbgCVeH)lw<n=cc?55QNwYa>(11MV)#q%35uy)=f15;oTJP$;deE^#+&)lgn-F$5zGp;=zmx"
        b"fSVtfs9zIdzj-vMB@or;BOuLB`eBpEN-_OoriP6HAKL@Kpk;WSHZna28L4t9<~cK6l@wud?L_+xZiGokmV>hnj"
        b"rJQ0F8oOyf*N@0r7Y|GEktixOO%SHVmoTY-kW$_@gl)+GeU2&epCqbua-EL!Sn!11BTi-QBG*c#qx$?z3W(798"
        b"%)X_XN;yl5XPQlgapfSLoacqkI3!?{mr!Dgy~Epl{2EN@D6Fx28fk;^cH>u8M(w=>;#i6s=i!BJK;D2eg1F^J~"
        b"nVrKdgbx!P0tdbp7C7V7p<jMGi9)p6Mp+z9G7@5nCWbdievZP^K>}_yIHV2VMV*998CA__Te4=uwhgsYb#m$)x"
        b"21QaV<fFxkR2)%7u~IiERlNcU2dzpR&Cw=1Qy$H6VN}Y)M#MRD8E>N&resY~`GCZmXETbjkOe<zi1K31AyI{8X"
        b"f`>KNOWVyB{4w}Q(F@`{Dy>zXFxoaZ&b)h)~u>mhHcD`yC5Wmd%kAYXhy7xOk}-URWk7j>pqogT6vXsDzk>Edc"
        b"+s&;%2Q@G3wWeBi1yQt-KhXbxO<&{6Hh#Xk1tW!si?Ko5#NSWLU!pwl75I(3>0t;F_>Wfmj-jbUhgB_s7PG#0?"
        b"|_sTjvp-IJ+=B)jjE^@WIR+~5hvF6VJp_qO<x={>0FeHOgcd{0{_C;-}R@-VJM)gu|BW<<V}i0S6`YJgWA?&wD"
        b"w-yp&G9YJ23+y4mxUKrKYW-*l<<b{|2x+uR52RGhc54QaMBdD{PvUvs07Gc_NH_GNL-csh$W)j|!iIZq^MH{H?"
        b"c2T>8&}^=UYu>&buKD!uoKTy=e_6<;ZhiUk#)_}reeow%^>66b^}DrdTYq>8uOZd{NL>53ga-cw(m#3W{sq(j2"
        b"%5eKv-*!g;Kd=<UyQl_i%$N9fd4rJ)UC&>o7E}_a<~EbL_2ZGSf@T(jqEKXD!0&>Z@{T<if^zG9Pl4)<{iFyal"
        b"5YC)_ZF=U@-T<Zb}M4q1FZo4t{#dW476-2+GP&jr-rcA<t~3yqgn!%j12^W*&^JzQ5OPMc7JFW4yRDM4s6v+3N"
        b"fBlrNo|e`|#Cf0h~~y^v#LSpmc#V2l#DjIeNLa!p%Em&PYhC90CMBVG(h!z>>8l;S8j{6XwmGZQQCjHP&}+m^N"
        b"vVLKFe*Nmb??AklQP*hz>e`wuW^-^ek)7sELf6$PF@4pv2wm9`^gTF@SbARzwip{?@RYY*;hz6l3UUhP^FZV;`"
        b"D*06vL3VYUy&hWL&qL}Q1*JHOs+IT?9K8gs=0Six{PAI*doE#(kP&n*`x4mZX%2z%Y`&(<K97deTEIL~oU{e&v"
        b"Ag|y_9l^als!r^C*)W<NwnmvD}j#`Mn`t(okcW?ZMh!F=2KdD9Y1>5H4o&fK?}c`?b&){*z=It6$`|@gkG!6i6"
        b"Z+m$W2$F%Plw0&*L=Buf0=;PUenc-@kgjllz$6Q|xVO)!W4JfzD1eP;j@--CawM&`z9JsgxPmGjAN(av#JWwbQ"
        b"^Iu{`g@{%Vd9bIX}cH>ia-bz2O<GxruPU>uLRs}R!cQB(I*G6^S-KO38ODiLIs;mn`5%R97N8kvWgkvVM`zOQX"
        b"x6^AjoWV%;3RbYeCki24q<>&c2yPx?Y)GEfdeXEBkP>Y6pJYlQ7_yRWKRbudF2K;==5v+G)*_LQt+Lg!~_$_jZ"
        b"Y-e{1-;x;fv2(9VIX2=ttI5s4E_4B}<D2LLa|*`Yy5+SJl+y0<9?400-Qnnpw!P+oAe()PPYaxALtShHKX%YuH"
        b"|1TK&dj^Qk$oG$MD~?9^1!s}Qz7sNcBbHn(2c^~eRz0i;i5FBikhCtf>|vh#mwm-Q$uhkqm*{9RsW&DqcvzO!F"
        b"L5RYSDsbHfw_vd92tHdP~Nzjo46gFHqM1&E_Qw=zV?ZL&5T9dR52C6K<#c-G)ti`DUHRzFrZUXAX)>PsCT*%2X"
        b"zJeqL)_YkshQV)(Byww}35<^>RAzw(9@0Gqr3=%Tp!=CjuQo3*Up8?@ugR`#-iAKD4noX`tn*8VTJ3*>N;N9EF"
        b"SpfVCW4Xm+zhrRaY#<tZjHsH^td;dGlz$(}{HptUP_d78Qmw&o>n4JxT_Ur^up95{d0usK_NK`_4r5&3nD<WUS"
        b"P$pD_^BY;R*OvpVz_cPSR;?D?RN{gZDQ`13I5TVt2{k2~GaH^?C_gKE_oW;HPhYthVgA=QH-DOWT2aU_?B<H+;"
        b"UzovAFz5M#M(a#tCC!fg8SWHCWyamV1L=b{zAatg@EO%Dm4FJkrDyIX|)nNRg3Zu#veTGZ_2x-y@6L&D^cTLui"
        b"oMl4x0cGb~St>n-qI0viDCO(@+qeuL{3f58sq+yTa=4R`i4Agd=;*)Z`v9!{F_3S5O#>$87>696#cYCF1f9&K|"
        b"38yaw~bOP<2N_sxkSOdY>dJB(yM(uIc$tnjS{dxFG$#OPcvnKy7Bw&NQW1<v@QqnvBqW6{BjxOE6d!<%fe(?H1"
        b"q&;*ptjhZz&DCe^+{7?xRNHELX@jWFl!uz<93u^Ubfg7N2gQsh%0O5dz>h~YIl6FmWR$=||V}<299=ms?50u1!"
        b"wlR7%n0U%t5Dox^VZ^%LKN2KE2T$K)Mf864#67D&!ovYW9!uI<jPX0MaYt>34>S{=!f>EF`GxM5LU4auf-vJPl"
        b"ZhK~!@i@06w4eVt_djl_;&<o7#EGmb9#=BIt*oo*m+ft>R+M41I$l-de_SyTPV}Z7Lqq38OqMI`@5%N|IP6>j="
        b"M1W1b*r>?k@2)@BiffU}SheT%wvw+#%`#AL^5AqpqEFkP~0kzx|T-8oDE8O{w1TR(H-$fk{Uq?_|MbDG@psN8D"
        b"8t1MfhLHEq8Ma1uBf%8_dGoP(uKSx>Mm?t{cb2`|+6G&HmWFw)*0+};!Gk;Vm&p$l;<{lg?QFhYtV^ww&P+iEx"
        b"oO{9wP70k&(4Qs8Kdj;=f8ZM7bMjSpOG#s{GielZ-W3hLDEg#;c<?MMjJwBvK{;|#yxpkPL?U&9nzI0J?3)Glw"
        b"psORj9UI?uKfaSSmQu@%^`UeJ*(-!QdU@-Apxl=jz8l$Oh{-@;O5Z@aLvuK%ZATwYq(yg}qmmGN>=@rV*HKP8-"
        b"<$=<$1@fSVud`El428YHMEx)=8z4A^%yYg49A(DtNvUl7KekBq-h#C>K&(Xq=8|=1m5jRL4FbE6Yo;k``83`R&"
        b"2##(vDUb+KARnj#r|(1D5A117mA+^*9RFhd}dLk7N^>wI&l&NX{MU5wts2S-Xf)QKo^B4XPnaa&#e8A$i}%z{r"
        b"P}{TpN@Z*X7GnWFj6yg6^gEs_km^VmaM|1DWVJ0<ts$v`;L3@HR>_}~a!JduTmXQ8V{vQTrWu0GrTVAt8+Gf$6"
        b"B|DEzRz#8;S2+pMo9O1}mHU`|W>j+ke(iKrmhx>XDBj-*EM07o2y<t{HCLI9^T|17JHZG;;1Fs*c5BDMQt{UnL"
        b"k3C9xUi=7gIN8>+6l2r{%=G8zl%_;^$P=g8aEOQSu0103mZ<g2_>9OZb27$5T2zq?Rq)iq;a&X<0R2Gg_Y8N^e"
        b"9ag~_d_YX!gF?wt}cb0&Ug#3BxE_vewD*i{u&dyEX36|z}T28b;y9V0bypsj_L0EjxPV1rp#w_3nC3@UJe5Q{V"
        b"Lr6NvIfBpjmqrmHch-cngP{!qf9xVoV^sf#~r5@lJ~PtOz`ZLcbxx(Jhd>zTwJ1Vz{B7i@ZX^iaFzn#IF+zI``"
        b"BR?~$V|z|Zcql3hLniCTlzd&`OhcLlER7J5V0iI+8zRYLaFAO~pz2R>wjgod7Ufd5oel?8EQtZq+|2e9sdU~z("
        b"RwFLD#75o$)umbA`$~Sy^R2EOK1L?plQ&|#Ak{R4bl4>;3TN#<hJD(+ct0;dO;a-y3aIMJ+dr^23_t@LcMQo$z"
        b"d?UDhj2GKTEUbP_8>f1nPLNVrXc<L*;Wh>%aw^kc+PUEQ-ayiGWzrgo!`L79ks;(cUm5Oe3lx<6gg|=Q6PBQa`"
        b"t&FZOTdIN=E(CogF<Ag6&V5~M>Y%sSt>vCZr)Ifyf*TVWXGu$JjqT_T=#II;MIfdg|Ghhv35Tfnkelkg(wH#qv"
        b"Yy=rCfi64u4dV4nsBXwx@i_X;nYs9USx%?@q5@Gj;&fR{cuUmz8XTdsrcYtU!_Sh|~kF>h%g;`!{WoJjcRkb6f"
        b"}`%>ar}p<oJ5<hKN&mbW?695eStFpvxwOyG+wrZsjZ0-Fe7$kkDNo^7GtBIIS)HVH(?)sHE49*cfHyY!SIS6D<"
        b"z?5B}T7A&2TOsO1)8alc~pX}ig9}=Td$<n08s6EF*5hiWhHN=;p=vJztV$3$7kK3+9gjGQj$F>zw5_$=6*)k7P"
        b"y#cfP@#AVM8`wLe(|}WN&IoaoxSTSuz{q$O3GPh%jsz$a!}4oPEF}USCnpC%ugD}Il=pB!W1jkvb{PKfy1?wej"
        b"NZOeT<lKVAy!kQFW8V2jm`wg#PE5O8Z2dK9dQ3m4+H6`m`QviIqHa4i*$p#Qmxmeh=ircnJki_P-wV=6Gdnm0^"
        b"*_Jv<Zrlu{R2W<SBdkWhOg;^pX%Wyd;c;wpkeQH2*>|<{2h?g&;wHROv&-5rXU?&>(q0KfLRUq--ZBe*hkrlF9"
        b"HoAoaf|y^iInK(ZVH9aq`b>6$=1MUBbJYC4RfT8QjBpn&(NS|rI(PNW_YsJyH~Xd9QJcVe>jvhK2+VtOg!S7hl"
        b"jsCdW~*B+rXU<L$f+Gr1F(u}$&wE9|X2252@X`{7@v(H(ZGm1sBsFtGVF;Rq2nX1N%xn#Z5-ep~v6--48gkGT6"
        b"qLBm9S7W9~5?Z4YNr@H(zlc6GN!g?vp>c|;A;v5tXcWB^^+Te&ilcDo6xlk$KhZb^fxE&KPA0N+oT#fM(>5Ye+"
        b"m7dVqI__0w`=qa-H7$n6;oYKsGahJu&P`e=|^2YXnMZD2~UO8%0MEcqC6JT8stzeuA3zNhjfaZfa{fM5O4;*gi"
        b"geK0ZR`>V~auB57w4s#LL)1-dEEOXL_UL=*aqM93lz=WD{6OKKHyb%EU)+$O-E_I!4r6=a+1=h-?fIxXT8&z!n"
        b"x63l}r&)`C%xl+7XxRFdgr{&@Cm?3DqV1;3bEJ{Y;AnjCI17K`i8z%aXQr@yC4RlMhyOo|t?kHeP7i}}YXV0k6"
        b"wPSv8dA!I6DhM)<0mGKisDmvp;yfO%DtrUY<Obe%&FY%nv#i?Fk+og<ziZAwi%7Lk`7!N|D(vmRbEXsFWK+!da"
        b"4-oDI7|*oVKz7l?r5tDDPSZVEI%K*zB_K>(t5jOgVHq!P5hN88GjpDiPK4nMt75`>gM~~z^>va%b~ypvn*lRHO"
        b"9pO3UO;P7+DoY}=P%}Bqt}_e7#=@F(_rGMo#^#MtGf=)*bJGHpBbf3{h2J|rm6HSycpW$<Wfk>OKX%k*EY}kZI"
        b"~+tSmZnTs>)WVSYKn-aK2s)Pm~TJ)M9NCw>1TK;i@yl&X#X9DwhBWuT0aDAT1Xk@AkzyeYS!-<*@o-HXbRUY#e"
        b"b68k>B*7)z<<D)w<OyGCxxZOZbK+p!bnb4v^ux?af<nQ&B&-BeTIKOuLHSZ*pO!jtVMC^eBy8Q$nf8KhCc3!mr"
        b"(v^{mXTosLDO;tww7Gy^+%f%9x^;c@aDSsf)M{sQ;{bZ-*6=sN|y22gncnw$MXK|HuwJR^ZgqJ)^Qg&JLTJ?)Q"
        b"U8~%v{#Ws~FMxg7k3{L?d>wtMft+T=obacoFEL|4v#Fjb@AIWJ>*Q1s1umIYyx6&^UiKje;S>!~y&Nu=Va~D^9"
        b"IT7k>$BHX@JfhM<-|Bmu<`wb>z`xvzpG%$rfT3ixf|>XU@!RU1@Fy7PkLiQCNUvH!-=qkl=UfQFI;;Vg~tjsQd"
        b"|0RF{PqN`KH9!k)cmhlS_75tkgM|o=)0KP4t6GP4mlA(Ev%Aklp%Xq1mh(aAH!AuvFJfiFxygkW0>&!<-i@@di"
        b"BVrVKZtP*NqNIO3^ZPSkYGwl#@VH02A0W)EkJrwr2*P6WbF^@5`zpkppUQNO24VP_JQ%EX<C=PXr1Q#9E`+HIN"
        b"{?7&<Yg8RTm^m5WUiD<>D=j*WZ^Glk6smo*|xgZ85ENQwX26Ze3>0|CHHf|F@0#PUC&#BXel}*T$t(%GM5xlSf"
        b"zy-rWL9LBU43{aj*x0ZI7@S6O`qWIH5_;z1A+lY>FzDrk&#0-a5H~e(K~%XXV&l`NuKCne@5n6pqgY>}Sa)L*0"
        b"ma-KNtF0S;wNggE+PO~5+KJi$pSQ49DD)O>x)l1b}lHg0-a8{TDl+A@JRFEC-E)8fIBGnqcr)6ZIS@Oj;DpH!h"
        b"-*&=%{Fy%*bNeYQ$PM&YYVe)aZalE8ZynViZaPdke;^KI4-7$!H0{d*nODD<JEmxP94s+#J|XYnDx_8TDV3Bx<"
        b"RPt(`~5A2Fkvq8S`$L)0k7K-Qnxq9o=+)XBqA<DIGLHDzEH4>;T!mA_@J%q)gdtvayD*1`%s4?vyik$uno%=er"
        b"d7}W=jrbf+G$ip4Q#Vl!puqgy~DMx7;w+JDa2<(Me@&f%ZCk>o%6%EO<1jLv@dbAo|6U1`=eTZ_C&e3lG&5mcW"
        b"N9q}454A%E>q8||G|ngc3{x$iW?=A*^qp4j81<TM-PGAyQeTrR9}1qSkeZbPej-D&6Um$gsbprpN`{+-0gGB;g"
        b"A7d(RENmOK^8nJ>>B+Py4QjgG(?dgOCi6F*dn(zNPwZsZ<K~@voHr7J<Vp22{p;5mW9SxSVcAF;kro+DahL4nF"
        b"<zIv9tgxng?96At98At7MeoDoSe?+msUts=(JnirffEV+m#_(bymwb#cwcm<iA?JzBh$o2p)VC10~*0#4wggLN"
        b"h(=_0&fH%MKuD3xH1r}u*tBxE@k;lK!rPLXgRg2}{<@QwEJ9Vi!W!;T%8uu$lH678A0OB8hiPqmOkTRSmki&{a"
        b"#=q~Gkv(JyVdKjrkLuo+)?V+I_b}43SiI?OIQ4n<lmr`m{8W|Cr=h93$n-C<I*`gFMy3s%=bcP`*i*W`to!C)n"
        b"Pq3V2;}sNHTEvB-1@?98;t=2@<99|WafPcnHYU>{t@K=5JQi1!fjXlv2i{9X!_x6FdO7R3)0f4i#S8~0O0Y3sn"
        b"f#4`Q3!87gc)AcVQDm&>1X-!!(JxmBSYW17_5V%ne5fX5R$DSHrctcn;6AR`Z?`dy6~X09)-t5>Wy}UI^i;CIk"
        b"jcVWEEM+pSeg9fehxx;fV~P$c&MhzapA#F0;}^6E`GK>NCcymnoWlYA$BxpKPh<O3D@G>Z00Q6sZ;pn1bJwsJV"
        b"Gl^}%F~)v+migDy&7Uy>F=oi9cuUL`X}cH$-)#(WCLgEVZ0Dl(zE9%hIVbiMs9Y|fNN62{ZQ3!@<tulNgW4&;V"
        b"4uZ%g(%yDDZ0)wN#%((r+!V`=D&ZZz-OwNVXIcAEMVswxg%MgqfW>SI(y-SHt)}*+bjgr|wJkRwT4u!;g$7hn("
        b"`bMuX02QRYb6@eZk>eNMIEwuQB6=P<LP!PJktI@%9!<g0MxxFVH6&4<qr@g?pzE1^@mZMbsOue6iv6e`RvAYL^"
        b"~A42XDsBbf?UQ`B1?`K*TkLD&!4zLqBqYShsA>C?8sxEt3mV{%m1ClSK(JDyV*tEKNlC_!j8a}BEC6>Hgq$+Vs"
        b"u>!1HD>;BQNMa0jDFylXUJ*gl@+l2*Xi&vxJ~m+G^s@D|GaJdavWCUhg~U1eVC3iwT??vquzUki}kh9D7ptzF&"
        b"S`xzE44z>jePJ=9O}4iuN>d=}X>s<f>itQspOCKz0FRD!CG-|RvInnhC@1$k;xHzh^@R=_z2stD;O;e||0IPjE"
        b"_#4VbK$ibw1;mJeNHPwNe^++i`blU_EZjSq=5{s)czfFiqzhzxoJ8E)pRy7Og+)=7(6!I2BQX<W>Or3Zz#V^U}"
        b"pD}e0CfU%13CW{`6;o?MSXtL`61QyfdB|O!J{bkb7+hplnwj*LJE^?{k@?!l_m~7H$Hkn^pBEJ+R7RFFmzo*Am"
        b"y*b0=;}9`>Y3cZ1)X(o?kdZysW#YPyA@`GmCXlsL1ytuympF+-lbDNg9gLmY}9)sl<5;?<M5@Dh_jL~*`X5Nu&"
        b"rjyEG;>`R!W8Rm1tww%ccjKHsUxgTzpEs?!#PtiMZOvF^gPW2-xYe7GYX+bcqR5OGV<XD1;b4i;IHuV)cb;?~-"
        b";Qf+Y*#W`Qs+8dRLjD>OAb_t%7kJHgcLjHt{7Khc-0(xjuN0H(;2T}<mct1yXtSG%Wfgz80)+4T;_yn{IynI6p"
        b"$`@&C^87!=CNiJ0inFR7#WL2DDOsHZgzSi~m86_h8voEJLth146u}LqFA<WnE!jABnM_-_KFFn%4*K<$t9DtPo"
        b"KgtKS|1cQ;!0XilXD*BZV%!Sx&j#ezj*UqTvSgtIDtU~_G7`)>J~su9YJf`?8?hCIB(11vHJJ+Ms?oyIBqk!Ws"
        b"fbY`tMMhOLgc=h+ayC~uD&MY1hLk0pqp*@2~|dz4JC70JBtjQ-K;Z%6X&uDqIQKWQ4k8`rf!vHVlq-T$`DdZSj"
        b"<RVNNSdiHn&+_=weHM_X~?#BGj0QX|Q5UfqFbt;XYs2h&6H9z&u<oN?3b2iw8>K)@7JM(fEcyGh8C08p#ARL^Y"
        b"fji?d=1NyhX{*S{7Nx+DXcVxEC2UI|fA8&6b=n4BiN1r1BMaAT%05fKb;GM;xWK1AqZ3|Ajn3{{MIbjr23ky<$"
        b"5MQDU+?WIYWgqrHb&%$ozh!S(`_zWsl88Th9FkKt)RhjlWLCnL+t{E`0jutOQhE&-Cn$hXpjemK&nMcc5Ktkeg"
        b"x+rJSTUn5Vy!ZLVcM+|cP40{d7@eP8s(GqRf+0dCTW{)nsji7s>SiQbz7YHpbxyCv%-5sqQLOMhE{h2yKV}TH#"
        b"#9On$q!`QHRR-^dQsC7Gj<l~eJ!Zk7OrSs7ltNX?_pt*rG>zNTu|;Adk#`k!b~mJCn3n!ge9ABv9!HeY+Nl%RV"
        b"%n!_smk7AxcmV7Uswiopv`zi=4vFCW5VTnLV`(8aXr{5x-;v(ZZMKM0ak;6}lNRgW|k^nVVmX8(zwQLX^#FyD;"
        b"R|%c|;lQB^Sybu_WHS}fhq8`HlOnwRMnR}AY}u<<2HtFDIVT@fr}7Ji@m1gb2~^%~20c^I=n%t@See-=J;#XIo"
        b"D&M#wg7dGc>D01O3nC3;KHA1;sU9I7&vjgQ#BZO+X4t3@%4z@oe1yKacI3eJseO-0t)qSxsp_Zw^Osma3)N>z-"
        b"s3e)$#uznosG!b@`GU3m@dlq6Obtt7qQl84kW0FYS;_V+WX=sgzhp;2&}BL!Pe#8(?yJ--Vfp2JfiB{<uM*lB-"
        b"d#|k#t3ft71hm=8!PJ=5*#e0)N0|fx)PO^c~P<e>#!us((<St6b(hn#9r>B=~D9-7u>@76~uTo>ueAVQP)c?Th"
        b"6kv$TZ-?v}^i`uTDmHRkFT9SSX4yW|c+8i+Dlo>-eIOI49t79^9DGy(?rdh1@H-m=no`w3kVg*{ZjlB^lw#qFL"
        b"jW+GQjdA~;ROCyJNMh9&`tj2GG$3)B&NdC-Xt<%}H92@nZw!33HGt!Z*f5rV==U=m^$FPuYSF^mie622^EZ(Co"
        b"I7Fiy1bRq9(nrR6m#MsFC(mRQM!W?%1MdR#c-B}vdxV@Z~=0ZwetnRdtZ9c`5<m1tuH?|3=OS^A6+<jwHS*rJT"
        b"PVSdY>!LKGEdagfukIa<UJg7yzgV+MN%2XgsZH2{iUDT4=^H;Bt5JZQg@ywHG3donh9LI%;434$$wmo)OD1eCO"
        b"&9WcxkjTdM+}Zb&sXxP;!kNW@xemr__BU;&NJ<BV9Z!^0->{XAZs<fPW#z$jEBBCsO1G6xk0xsb7&un1Fqf&i#"
        b"Z)_n|sP*<YvJ<?6c)eH5TY$Hv&2p&KmMFnwwud$H_6|U0wF<^v(9JTkq|LMKQWE#hj=@6P$>;9&gk%U^ASha72"
        b"aA%qPWTZ`dnVTLhL<dD@wgLmQE2dHS8BNz*RH8DXxw6uc@1Jca{p^fw5U*}1v~2{1V4IC13X$-$F)kqZ?9hH^m"
        b"+8267!ijc6%QJkHY{$upX3%u}dCr>&)^j*Heo>DHbcUgVQ-jh!m6L!>nCbp;-)T0mEs}G&fnmnzYh^H6{PM&o0"
        b"YA0X%$UbqN?2tD2Yb3kt*nP<fdc-@9PVqAHjgQ>E45Ra$Q?Jv^67*tvGfNkw<Mo~0(eKYQz+Pt_H}ay-yz6u?%"
        b"$#_D65e?^^!oKodX-%7z2HqMMCnclloD^=Yw!T&ZK2_N`18J;Nhz4afQTdSvB!K1LHE`3u6@eO5p@52htF+4r*"
        b"5XlS|yu?<%i-_3@MS0rq~-XhgA^79@trGGD?=7>T)M|5%Vpo#W3Xima#jQA0RgvXB!P?H!E}Y&Qc`A?6kPpQ8c"
        b"9s-F7u3t#&(P3ZW^36T5vSVF{knXHj{~6V>Q7ogHpuxUxxB)~i?EE!lHs`6GRvy~@{FPQx(L&i~QU%aH6064b#"
        b"72ab7I7)a7Ci)=x5>t_CsBd2f}In|CO`I6KYbR4u}oa2mB^7(m=lN3B6yt<rp7pPC0J)si<EZZEysK<%}Jef!s"
        b"@lx$C>Jq8LAl5st<30inBmNNw=KA>9^W!6@wWQTIMDDDkOgBlv!aYjKWMCLVQ#dhxu;9*O>UJrT{}<fb7P)ZEd"
        b"qmPs=P1oh94$l#OY12i1d<7)Y&5IpG|4{REemtF^9gsP$i~qvzwB`v+b3UTduF4e;gtFzwKLg3>hUS%F;kV<so"
        b">3_Byv*bDP5F20PZDL>xG&5V<r99{UN5hAu0@MGxqkVi!#JvR&f>{Me8HaBt-!#+3HY^H>Ha#`QAlZm|1eS*Z9"
        b"+4=8&_TLDD40GS1TGZ9RVhxe=@sr9H^jIZI_(F83ofTjC{@poq!&FP?rnVM7*}ktHdjEMVScA_yY3D6J7;uACl"
        b"NLyxj1%Y^VAWh!*$Ok|O!cIa>76hM^i443;wdO;U-1yeTBt%QK`+(+dUKAW+$Fj#ot*_0fQqeXfot`VqfferhT"
        b"{HS)wG+<>{#bez+0)aWbm-)cNYHpc2NcfEl7pZt6r|p|0?-@%%oOa2vXnK^gu~D)h*>!YPC<agy0}yjv!<^&Cr"
        b"z}E58dLfmNh8Q}{78A<vXnhl!W`SnDZ3D%fcJ8Ro7vGRHVJ7wc4=F^VimsKaXtW%XVTWtSjomVZ#&#PtCpyxi3"
        b"ovY4Q^_8YTl8Yf*O!>N!S$<ByanYEtwHL<qeVEHbm0)OC(o}Gi65Lb;D_tP5zTU#4XKDO6nk+AbC(FZ{3?{U*e"
        b"=Y@+4P)T|@=~ZQX-+KTXU-Xj2|;`o(Q{m2TnFH)&7d#A4?sxbvx_Y!dH8Iz-0pf7Ft=9kJ_v!DiszkNM_3_NLI"
        b"TjgX8BxdDb<f@8=?ENAWk{uOKs_oyp#>Hie-N05A7>`yYke{!9QD-~1oQpPsnf>F|{X(m0%+c7r<sc0lSaA|+>"
        b"i%A<YQBiV$cyCD!G%JX0N~b8m7*)i{#DmEj!cvAf6ALscgr*S;^u;aSq~|!0P7|1oS&A^qgBJ8birL0FA)ADAm"
        b"!WbYpEL;-97hQ+a7R_Ui1^hmie!PxlWz1#VNS<max+kb?4?s@7%t+YBroh(&DG63ZZ-4b&9|N>Pu-PhfZS9mPT"
        b"HA$XYTdAvZG!bG=pgfiw@=ndBMeO2LW%)A(v<wXXdNimX_J?<_7k8V5Wg9Snehru*>)CL^Gkk<b1iX%XRUZ9Y6"
        b"P=X0^vz(mb+4W}%bUw-wBj3rw@iB6pW(xeC(zs+kNAIR2yfL2^t|;c8oD+xzpxGfq~g1^SYiv(tt;%>y7VdB0R"
        b"uVw|a&mzHg!&o6q^ws|b?cAMgU)s$#6vak<h(gc;k8#NZc?Ay7t$I_Pc;=i`@K6w<Ow+gSh1(r78PYZ?3Oe|Xo"
        b"{52ufVu_blQQhxu!vECOi&dGj_W8UM-qZu1iSMkiOc|e^lxAbj0^X}H<KAX8J0&IXNim7n^n_SM(`T!c!?m<ne"
        b"hFAQvu#UuxR{C1tZr;2v{*PZija!h>t=#ccAm$~j%gOgz}rNcLugp1B|ktgVs7?KtkP*SqXs)W<;B7?b)yl*_G"
        b"Otb^Lp6VP{n-jdbY8RZGRa#o&}>H)opR4-RzVDHe@zQHjaox1AZhV{lEzokNDMqV(uLB8pk1`zbm|-tBq08M~*"
        b"4XJ7jD<n6<+R*{HGrspO5#Bx~fIUPkV5R8?C0o(n-MM`n~q)I2|kA)qhB80hl+$4R;Eic9O-2h+IFlqe^Pd1*U"
        b"}WGwEpw8|yfy?n0d<@!0jf$}uU$IhGnR;JvW;=G;Z-^59Fgv64ac%gcUw-AT8ow;ho-8t1U6T@h+1qN<G8Xya*"
        b"M4w|4hD3Sow1Z><`Gg{O(pu3@nT$a`k4L15B$-EzK{`7cBk3%is1Gy035@5+#sjjG_)PTyEbx*5I_CQI<3hiNp"
        b"LfO=a>Et=Y66sjOlp*Lm}}i806r-MCG!RlHJ@DTI$%GyDv4Erx}-X(8VYda-fVB&$VdK`%cI(TH36LF6<$~sCj"
        b"5l$OW#1b%n4s={&`6}pQpFi5xmO=^UtQZ|8l9{k;1;G?_FbBcu5bxD(dHt_!XST8_K=jzoyUp^sbPvSwQi<qjc"
        b"n>d)-SVByqz^-B-QrY#Ff*+<#_Sc=h8PM0NMYRdcc>T&99#1YrXV<!CP+d-(>fce(<RWUM%g_X$(N_nLbid-xW"
        b"&-@Gj}t2liP2%i4Ktz`F%3#9X}D3yNkw8F39toVj~;s{>e)5s)Wbl<$uH1ea_zWaOxVh#`d8Jhn2wYm(%`ao>6"
        b"m%P+&G{Qsb4cgtD1h7E`H0J)XS5E;~!B&sQ+O_sojF>=|86~3oSnm;X1N?Cn$LdHH6YtF&r#4Z*ik}euTUhZc%"
        b"63j!&}aGfZJ9d+5`8OxPKN9|2X2<%-*5iVhXk^U<?945d<Wnws^bq$Jv}w}#V|VDC5H58tg1h;s((YbuHPkq3}"
        b"5r*h2J%Sf4HiDeYdW^yGls&@4=S;*tEPb{#EupIQohkeb~*nH_hfoKH?_dk4xWiOXS&X@sIo!3IFJy`1=b2RIQ"
        b"dizuwZv)%@xXzpVz<&nm2cdlav9{Ky}8AZF_2YiiIGr`@W5Av+Sv@J_yJ!2S~vA@~zE$q`iQhj5tj$4k-UUB<-"
        b"!|0D?FcigY=D<~u_5Z!0oTJV7SnYpWXrjO|-gW%>~^n@lE-S1SXxn~a}Gmn8-hjOB_IrU%0W~}coGV}i=nL!%z"
        b"e*wwxa_a"
    ),
}


class Gap8(Gap12):
    def __init__(self, res, code):
        super().__init__(res)
        self.coeff = {-7: (148, 125), -8: (160, 150)}[code]

    def bounds(self, z, x, y, r, full=False):
        if not full:
            return 0, 0
        h, k = self.coeff
        g = isqrt(r * r - z * z) + 1
        D = max(0, max(100 * z, h * z) + k * g) // 100 + 1
        q = super().bounds(z, x, y, r, True)
        return (0, 0, 0) + tuple(sorted(q[3:] + (D,) * 3, reverse=True)[:3])


def replay_gap8(spec, data):
    m, k, mult, start, end, res, extra = spec
    B = Gap8(res, extra)
    extra = 0

    def rec(b):
        t = tuple(point(i) for i in b[0])
        r, R = b[2]
        if k == 2:
            if b[0][0] + r >= 2 * P:
                return
            A = arm(t, (point(r), point(R)), (point(0),) * 2, m, mult, extra)
        else:
            l = S * r // (2 * P)
            u = min(S * R // (2 * P), high(t, S, 0)) if k == 1 else limit12(b, end, k)
            if u < l:
                return
            A = third(t, (l, u), (point(0),) * 2, m - k + 3, mult, extra)
        x = next(data)
        if x < 5:
            for p in children(b, x):
                rec(p)
            return
        x -= 5
        if x < len(DIR11):
            ok = supportX(A, B, [DIR11[x]])
        else:
            _, tilt, _, n = SECT11[x - len(DIR11)]
            ok = testX(A, B, 0, n, tilt)
        if not ok:
            raise ArithmeticError("failed path test")

    rec(((start, 2 * P),) + BOX[1:])
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


def region8():
    return ((700, 2 * P), (1610, 2 * P)) + BOX[2:]


def zone8(b):
    a, u, d, v, q = (x[1] for x in b)
    return (
        b[1][0] >= (1740 if q > 500 else 1610)
        and q <= 864
        and max(a, u) <= 3584
        and max(d, v) <= 1408
        and a + d <= 4320
        and u + v <= (4140 if q >= 640 else 4224)
    )


# Third anchor of the long arm, after a small second angle.
def outer8(z, r):
    c, s, v = point(1610)
    return (
        z <= 0 or z * z * v * v * (P * P + 1610**2) <= r * r * (P * c - 1610 * s) ** 2
    )


@cache
def size8(a):
    u, w, n = a
    c, s, v = point(1610)
    if outer8(u, n):
        h = max(0, (v + c) * (c * u + s * w) * S // (2 * v * v * n))
        return h, h + 1
    j = int(S * cos(acos(u / n) / 3))
    while (4 * j * j * j - 3 * j * S * S) * n > u * S**3:
        j -= 1
    if 2 * j < S:
        raise ArithmeticError("third angle")
    return j**3 // (S * S), free_suffix(2, (u * S + n - 1) // n, S)


@lru_cache(maxsize=50000)
def cap8(t, z, b, r, L):
    c, s, v = point(1610)
    u, w, n = t
    value = r
    for f in (1, 2, 3, 5, 8, 16):
        g = f * r // 2
        Z = z + (g * u + n - 1) // n
        X2 = r * r - z * z + (g * g * w * w + 2 * g * w * b * n + n * n - 1) // (n * n)
        U = isqrt(Z * Z + X2) + 1
        if outer8(Z, U):
            h = max(
                0, (v + c) * (Z * c + (isqrt(U * U - Z * Z) + 1) * s) // (2 * v * v) + 1
            )
        else:
            h = free_suffix(2, Z, U)
        value = min(value, h - g * L // S)
    return value


class Anchor8:
    def __init__(self, t, d, q):
        self.t, self.d, self.q = t, d, q
        self.extra = 1
        u, w, n = t[0]
        c, s, v = point(1610)
        self.M = size8(t[0])[1]
        self.minrad = d[0] * size8(t[1])[0] // S
        self.L = (
            d[0] * (v + c) * (c * u + s * w) // (2 * v * v * n)
            if u * v < c * n and 20 * d[0] > 13 * S
            else 0
        )
        if outer8(u, n):
            # Numerator of the upper radial function, scaled by 2v².
            self.line = (0, (v + c) * c, (v + c) * s, 2 * v * v)
        else:
            A, B = tangent(3, high(t, S, 0), S)
            self.line = (A, B, 0, S)

    @lru_cache(maxsize=50000)
    def bounds(self, z, x, y, r, full=False):
        a = low(self.q, x, y)
        b = high(self.q, x, y)
        f = max(-r, low(self.t, z, a))
        g = min(r, high(self.t, z, b))
        C, D = self.d
        H = 0
        if f > 0:
            h = min(size8(p)[0] * ((z * p[0] + a * p[1]) // p[2]) for p in self.t)
            H = max(0, h * C // (S * S))
        d = self.minrad

        def sphere(h):
            if h * S >= d * r:
                return r
            return (h * d + isqrt((r * r - h * h) * (S * S - d * d)) + S) // S

        L = -sphere(-f)
        u, w, n = self.t[0]
        if self.L and 20 * (z * u + a * w) > r * n:
            L = max(L, -cap8(self.t[0], -z, -a, r, self.L))
        if not full:
            return L, H
        V = min(free_suffix(2, z, r), sphere(g))
        if self.L and 20 * V > r:
            # Upper horizontal component b, matching the fixed lower angle.
            V = min(V, cap8(self.t[0], z, b, r, self.L))
        M = self.M

        def upper(k):
            A, B = tangent(k, (f + g) // 2, r)
            W = max(0, A * r + B * g)
            beta = max(1, W * S // M)
            U, X, Y, T = self.line
            h = max(
                0,
                A * r
                + (beta * U + high(self.t, T * z * B + beta * X, T * b * B + beta * Y))
                // T
                + 1,
            )
            j = min(M * W // S + 1, h * h // (4 * beta) + 1)
            return D * j // (S * S) + 1

        return L, H, V, upper(6), upper(5), upper(4)


@lru_cache(maxsize=1024)
def anchor8(t, d, q):
    return Anchor8(t, d, q)


def low_skip8(b):
    u, w, n = point(b[0][0])
    c, s, v = point(1610)
    return b[1][0] + b[3][0] >= 2 * P or u * c + w * s <= 0


def low_check8(b, idx):
    t, u, r, s, q = [(point(i), point(l)) for i, l in b]
    i, l = b[-1]
    r = tuple(S * h // (2 * P) for h in b[2])
    if 0 <= idx < len(DIR11):
        return supportX(anchor8(t, r, q), arm(u, s, q, 3, 0, 1), [DIR11[idx]])
    ref, tilt, which, n = SECT11[idx - len(DIR11)]
    d = (8 * (i + l) + P // 2) // P
    dd = [d, 0, d + d // 2, 2, d + 1][which]
    zero = (point(0), point(0))
    opp = (double(i), double(l))
    A = anchor8(t, r, q if not ref else zero if ref > 0 else opp)
    B = arm(u, s, q if not ref else opp if ref > 0 else zero, 3, 0, 1)
    return testX(A, B, dd, n=n, tilt=tilt)


def paired8(parent):
    levels = list(map(len, paths12(parent)))
    return (
        len(parent) == 12
        and max(levels) == 8
        and levels.count(3) == 2
        and pair12(parent, 8, 3, 0, 0, 1)
    )


def covered8(parent):
    # The paired case additionally requires the central dual verification.
    if paired8(parent):
        return True
    paths = paths12(parent)
    if max(map(len, paths)) != 8 or parent.count(0) != 1:
        return False
    q = branch12(paths, parent.index(0))
    ps = paths12(q)
    for h in ps:
        if len(h) != 7:
            continue
        other = [[len(p) for p in ps if i not in p] for i in h[1:4]]
        if all(max(b) <= k for k, b in zip((2, 3, 4), other)):
            return True
    return (
        len(q) == 11
        and q.count(0) == 2
        and all(q.count(i) <= 1 for i in range(1, len(q)))
    )


def facts8():
    c, s, v = point(1610)
    if P * c <= 1610 * s:
        raise ArithmeticError("cut angle")
    u, w, n = point(1490)
    A, B, C = [free_suffix(i, -S, S) for i in (7, 6, 5)]
    if 300 * (2 * A + 2 * B + C) > 5 * 148 * S or 148 * w > 125 * u:
        raise ArithmeticError("simple projection")
    u, w, n = point(1600)
    if 300 * A > 160 * S or 160 * w > 150 * u:
        raise ArithmeticError("shared projection")


def replay8(higher, data):
    m = (3, 8, 0, 0, 1, 0)

    def rec(b):
        if higher:
            if zone8(b) or skip(m, b):
                return
        elif low_skip8(b):
            return
        x = next(data)
        if x < 5:
            for c in children(b, x):
                rec(c)
        elif 160 <= x < 165:
            i = x - 160
            pivot = next(data) + 256 * next(data)
            l, h = b[i]
            if not l < pivot < h:
                raise ArithmeticError("empty angle split")
            rec(b[:i] + ((l, pivot),) + b[i + 1 :])
            rec(b[:i] + ((pivot, h),) + b[i + 1 :])
        else:
            ok = check11(m, b, x - 5) if higher else low_check8(b, x - 5)
            if not ok:
                raise ArithmeticError("unproved angular sector")

    rec(region8() if higher else ((1088, 2 * P), (700, 2 * P)) + BOX[2:])
    if next(data, None) is not None:
        raise ArithmeticError("unused codes")


def verify8():
    facts8()
    for spec, data in PATH8.items():
        (replay_gap8 if spec[-1] < 0 else replay_gap12)(spec, read12(data))
    for higher in (False, True):
        replay8(higher, read12(DUAL8[higher]))


PATH8 = {
    (8, 1, 0, 1490, 0, ((0, 1, 0, 3),), 0): (
        b"c-muNVqjtgq8ujHR3Ht4si|E+sw<U&2}q|hq=ErN3M|dg4diwM0MA+o*#"
    ),
    (8, 1, 3, 1600, 0, ((0, 1, 0, 3),), 0): (
        b"c-muNVqjtgq8ujHR3Ht4sdY@LsbB^}DjK66$gT%6y8*Ii2$2"
    ),
    (7, 2, 0, 1110, 0, ((0, 3, 0, 1),), -7): (
        b"c-n1IORmH)2t!C&_mu2%hGY+O=&?=G(UV>qQS-3_)ZE@TEFu7cz;ViIpA-|JDBQdSjFk-FE-yH?L4#jT;1#WqN"
        b"iM8(5`onU1yd!J4w#Ea2}JQNfrcdllegj&QG;Z;c35a;A9qWl2`{fnKjwd_yMVX-N*usH9VZ7>I!~q0>gjV1Ut"
        b"=&k{3FnFIyOfY>owg8lU(ZS5~woW8$8{>$z?vleJDEtZ9e*oaANkY&%J97K3@ihae4"
    ),
    (7, 3, 0, 768, 1110, ((0, 3, 0, 1),), -7): (
        b"c-l=+K@J2l2qGjs_m$rE4SLs4FY3%@(`knS5>gO{2UnXXb>;;H#a^TMYoHkuMXQ!@3?HMxq#zA0pUHy$K}rbr5"
        b"e!X4L@QB5jirq}o`lmJbY$OUNP2?vWlGPnN>HjT+8Q;eY9a?LC4zs<UTRI9)w*^)v2VaQ_>TPS^;A_YSK02mm1"
        b"b4!Lwx}_RX+>"
    ),
    (7, 4, 0, 0, 768, ((0, 3, 0, 3),), -7): (
        b"c-muN;%8uTWME}tU`=I6O=V(WssmGX3``6_iWLAi76Zx"
    ),
    (7, 2, 3, 1200, 0, ((0, 2, 0, 3),), -8): (
        b"c-lRUI}X4w2t$#j%sFERZ#e_(&_mZGRRZE;9>ieRs%nS24M`MXp*kqvpwx7wp1=xEPeW7(#NLmnAJ+-eZy{;rf"
        b"W7ZH-!`R#V5&)9kejzS<~+<AdLMhEBkc"
    ),
    (7, 3, 3, 768, 1200, ((0, 2, 0, 3), (2, 3, 1200, 3)), -8): (
        b"c-ke7I}X4w3_=l7=gc`?1~#9e+2bC%&<;lC`3qw30<W?b=K;ZiDHcR^Y@rlh!Yvu7nWAHDY+|h_am*6mm>cxBH"
        b"oGlg#|MC)$L+P}C`W>}Wn($dN6!mDQ5+E"
    ),
    (7, 4, 3, 0, 768, ((0, 3, 0, 3), (3, 4, 768, 3)), -8): (
        b"c-ke3!3h9B48nrYw^O>t&3@8?f(ar<v$Z*Jut*wJ`4R1`s_*FoYB2>~"
    ),
    (8, 2, 0, 1336, 0, ((2, 3, 700, 1), (0, 2, 0, 3)), 0): (
        b"c-n1EK@Pwm2qR56d)@<k;|+S3Pp`<9>@YQLDNqgey_ts0!oyu;H%oMpf35&)L6xY($lM~3`wg#&L<!2SG4kmP_"
        b"c1O#FEK#(^9vOQPRYqY1gw_nV{|`U=LQMUEJO"
    ),
    (8, 3, 0, 1120, 1336, ((2, 3, 700, 1), (0, 2, 0, 3)), 0): (
        b"c-k#bF%APU2(v8RoHu4*%gor@LmypiDhL>3NCIN<0iUC|f(IwSwiUQR#0QLEptwtofXac<MM>Os32f|C+AJh9A"
        b"*Z#sCwq?95%+yfS1WzAu|X#jUMF^dg_e|Lb9?)&o;)_w#D8&udPO%B(nb^F^z-iz;qWvf"
    ),
    (8, 4, 0, 768, 1120, ((2, 3, 700, 1), (0, 2, 0, 3), (2, 3, 1336, 3)), 0): (
        b"c-kF|u?+w*2m`H?QfIyl;4U*HeOUU<OBk8MAT$`7(PC^7yJYOPY5N#uq;$EJRTnz=g{yFNp#1Zv)0e1W{(hos4"
        b">S"
    ),
    (8, 5, 0, 0, 768, ((0, 3, 0, 3), (3, 4, 1120, 3)), 0): (
        b"c-muN;%8uTWME}tU`=I6O=V(WssmGX3``6_iWLAi76Zx"
    ),
    (8, 4, 0, 768, 1088, ((0, 3, 0, 1), (2, 3, 1610, 3)), 0): (
        b"c-k#cOAbUK2y2?S_KYsry)(!j=Fn5XM2obwen2cPY)!6T;rDG&jreVpvJEt&LDNgZGJH))!8HwPEnvc&ZHFaXc"
        b"E{m4#F5piRsbznaTgP-E_efsmI7H}5rM$O<-=qqIy|e(KC{SL2vTwx)a0C0q!7>E+l$TifD_p+Jm{F&jjMYxF8"
        b"V%QIvuWu`25o!l*B(O"
    ),
}

DUAL8 = {
    False: (
        b"c-oCwJCY;05e1NFSqf=g-DPZ9dkB_+XhV#c5hscvYkG$vs~}(`SJvut0v$;w(R(kmie&F9VrP5FB9KVr=j8{ef"
        b"ByY<CBLNKzvNV23?DU>4^~gD>7&(THQVWIcKU1jTT88-F|d_S_6f78EhSZ}b~>HgQosKd$%~!Onalq;awDHJDa"
        b"qLEPanQZ_U-#tnqh8fSer{q*r1J+()c>cunN`~{Mx=^rk=lWAIy?VKHoPjcKU6}e>vmdQqzYQ-#pu&+sKycr!P"
        b"=oU}&^PK{A$s1ypnnOZx7mJ^grrg!x5Q$muLnDEoyf*tRT-D6`en&dY+?4=?AG!E*uYCq}{M<>epgH$VR8*Z=z"
        b"ArTqK*nt%Ln&8K=gfjhLQCs?hdW~Wxq>C~XUeQZWSVb2Rla)tei{b93jqn2%84lGK^SlRN&`ij|ndbQIl)Jv&A"
        b"Y_5iJ!QECGAHIY5E5_)>W|yI-PY`x;GGEqdspZjTqS3+dJo2zXCipSz+&~VWoVPp%l<Z`XY+&fKeH@n8df7Ibc"
        b"}#=#Ph-@)u6f(A`j+Rdrd#g4aZw$1$rmuP+2A4jJjx}18ugM-TPib;Sq3}?E|)QK9dqUh@gT?AxO?7ioa)$Mln"
        b"tB=t7fk2HfK$}bZnI0;F(0Pq^0Sh;UUZq(N8dUX|F{VqjeJP2>$Yk!5+1&vummXj8Mlqcoth0yDbI48|f7q^a="
        b"Zoo26N%&6)54>r89`-o?_e&)*U)NxgGR7uc#v?=_#OW^Mz(EOa@7;|(TC-FmwLcGw6zwZ$gB06AE@z#KK<p?B^"
        b"FufX1*+y*CBm<1$jucJ?FIG0|m-z+cl2CXs#gybV(4djNbc$k#dCWu;{@ROyUm);kUgC#?3<!&IwqZX1&f)dza"
        b"-e$GZxngm{+R0v<l~<aU;DN>P+g@Msg@AZv7_Gn-CJ{reIb^X8zI2c}<oFC2+u992zm@hzqO!v1We_3>)05@{;"
        b"k-cxZe=TxLcHJ)+d<%c01kz53q?#TG|N-)gCwE?1&q&0YK;+~i|*XXL?aiQ50iGj!A{r~5W)gCE|!6!%3FD8LG"
        b"CkmZa|?V8$60dm6HSzeiP!LB5;f$U_~NfF*V5G4i2EyzH}gHrcf7*t$3W|OxJeO`C^6+zl%QcK?xv{1cqk2Qu&"
        b"a_+<p`a_;HQ#2ud<@x><dq>`RO9UbQ2U#@)&6QO1~dJwVfA&wlLLxdW-d6ExUoE^r+{X?^LK>wMy8U%)>xLQp#"
        b"x7<QSoKO+p;WlNhj_9Rm{yylCoE9gIMn<3-mtzvj9NL>t_8GghVG7y{q0mvB1EfKOXJD@1rgLw{g$f$|<H98#Y"
        b"Y$#HPa@FCfe38**3(#M*mY~`aq6<O|Imf}<;lL?`K$yHj0&+7+4*9^J7F)3gCZJR77DN}Y-=I?-+AVJ|GxbNVo"
        b"U91=&uw%;{^Bke(e8uV3}Mv~-II{RWXwDuUq=E7?<+O?tZne@x*_+72C|4Bqk+)_qLmqkX~nY^$^u*s%+vKvn<"
        b"UOKb^`cGantR<8%czuIU`1j?;)HCr$y0;-!LXQFvFR{DbZQ8hscUiIcb;&P%Onjj@^v2JE8o`yhx9tEPz%kx_C"
        b"{hI~?|Ri-g5ExozS;B8n8EaypVZ;|qTnyj8Xr{f%G;&WUxxP~VVS*pKnT;<mg+05C5YOA3*o2hWr;7dK^$j8Lc"
        b"02ULjlRVq~vKw=ZrXzpnEe1XvzM2Nbrd-CFNk5s96<8DZMQM)bN!M0&U289sDos7v9JlH3csR0zT#N<TBOtxNo"
        b"zKayj33sI@5PuGO(E;(ulLR;WfM*$zFBq;<!jT^U&mA&?j&)X%m-g($36DSy=A(3Ef=KH<DzhnqR$9%AGJd-?R"
        b"w$Na)}b_>WZ|(3dSN2U8-PK}!lvUcQdqShyw;-fv3fg|++pOG+>R_z45c9_CWcgvdC$>RxQasPgFwjz-54x2X%"
        b"%=_`xRMv?&?DpVCzUc%qK%BXWJ;;N>sBwlR0VH5{YA*-E)bJ?rBG!SD937Df!Jk(G4Y*kk7%p!$%flcj$odMB@"
        b"mq(ypYbzDERPp(lNmEJUGKISc?FlCIuC^OF(NGl!ycIMBHF5_&i=d0(%wV3Hp;#UoMlVAvpXNEYC!s2<P;%n|C"
        b"VQdjDC<Qg*>ZQ}xjt(4=u{>f7^TvaV%sMB4F7XtZimK64r4)S+(!BQwiqlO?ZrfWjH1q)6%jzaB{?MdM$(;YoW"
        b"7}CE>5be->NA=ivyr(5Rc85u@a^G7`#BT0Akm<a9*xlnV<-=bgLC6)pb9dd9sh%{P(i2a7ae*VVmVnOP*LC;Rz"
        b"DcZ!Z-Ibb*1Bj2Su(^h$<%x0^6+(kXXYycgV9U$nEI1|kwb(CN^?(ES*a_tesqV6r#o|7Xn*G)(ODhaV3~H)cm"
        b"PnUq)t|qRehxwe>Lv_&pKIoh_Vu4stTQy>vty}A#)GkW6U10z%;jq^v|a=3_c+)M>eRD>pBl9GpG;a74_J=tJ3"
        b"WA9!E@VO1PehMvBftf+JhfNi5k6NSIV=E1S_iD(jN<IIqqfb|tio(0B&&bHGVGbs{_QyU4MKoQM2&XDw3&EPs-"
        b"E(h&+W-XmO}!1^G_eZg+IBr8yTWvm`&3HIb+V8<nO?qU3$^NvB)xKX@3?&l#DFD3hkLBgTP;40zatL}K)D~jjH"
        b"<4ltz<~><b8@6bE7;+edICWmJ9ow{2yxl8)#*3smckl0DiIa;rn20m<MHam#e=sO`=t)Q8s#p|z@m1n=zePF-H"
        b"<qU?y*tG_pQoND+B5HQdhDx0toD)FK&9gdZHtCQGUDUPF4$8F&xl?*y`7>xG7hCY$x-4kf>%0=y6V}&OQju^R6"
        b"+It@4JTSNs0MXJp)(ysG^aWUBghx#gkIVdOQ<RPfZ^!9>q;zKMHKm!4$$D+q^3y7KJ=Q@t0IBd#?V>z#5r{VkP"
        b"goVCs>h7v>Z}e6MBuGI6<Ai4=aOKcu{W?FI=ubQ4*cdvm}*WCQ2*zdYN;D+|vd2mpF~UP)T!et$($mwg^p3()E"
        b"D<p@!5X`mieR?)ts>lJ!kacVE~TKt?<{Q6{XUT4-(3P+-VKs?k?x7UDkuYM-uiLh%Vn9TrFs3@fGMf?d_52$iH"
        b"b>@O-xjkdqbFnrZ$Be4#h&cQV%>uBg*Y*2~{a`3SJ)a$?&W_{(0I7NF@#QxfIJHIDor`J%S*6E>9t!#39vq=+d"
        b"9PUBn-%$P*VTFicMcW1W2DDr%PzD&q^(kw^Vzc}5$0Dj{qcsT6TuSs0orz#QF-IJ%H`*vJlae17&&zGFxsOf21"
        b"<^wnW3CYK_Vn}^%Bp+$*&SDlETq0996~rXv~{_a_7mK#_*CkRe0lC;aU_JGcGznl=ikx@aDpzkh{7W65{E)s1s"
        b"ye(FvWl>Q{m}m&jK9L|kCw>s7rO;)QouX<y?<`>W3ROQpMwV(P+6KO{9+UzaO}7POLj>(Cncw3_&e;(3U!UG$F"
        b"$nR9%5(R4wJ5N&!T;<x1sr*)~y7Xf_b(YY-7iyF(ioF!e5JG=YucR#fqWw9B%RbFZ@K)@SjE1u2o4ws3=a2qz8"
        b"%cBZy5evTCfIC{VzP~nNO#%Z7nbX@szI+{&%WbB&8{gZAS;A<(lI1hoT{Qi8zg@G3@%>pBRQQBRH@aqPy1ieTz"
        b"afL;851Wvjm>WX>bdD+pR)6i+(r*OaEw=3JTNyR)L)Rzh0P7z#0z}mZDs?g7p;J%u}L9{FMeOnd3I;uts&ja0V"
        b"A!jTfa4lq+wn;`jwCRsVE-2gHuFiZR#Pi4(~lZgYd#kx5UW6x2zT}mI+>Z)s$h|7B8M&lFp==rb+|aedVPj-}4"
        b"Cp0#a$W#X}j79X>>WG@eGW%Q9zk0MWk7;vV38H~1#&T&GufRx540=v|=R7gfDbkg@rF0~v#~`A&RW!rI&4Ft*("
        b"6b_0HH_#;d4_dR2D|H{HtibLMyyBG?oM||8C<Z)yUy&^?MR~9j4iEE<7N+%?OE7)NHiiY4P9R1Jo+YU~KyClhv"
        b"0_A6k-u+xu>y;^xM-3>dUt1k~)5)WRy1UsXEUs6AG93YXEMoSRQiv50-_R>I>7?5n^?HkddFZ7y2YIE0m@d0Ad"
        b"c#YRQ+Upw1og~YVGG|u@Sht)Y%y8+|IUl%IM^LO>Z7&5<o{Y~`Nf2uJ@H4?`N9xV{0|fm6!8"
    ),
    True: (
        b"c-pO6OOhnFk;N~$)Uh<%K0<bwB}R)1Dq}hqRhD5iE&>ABriFNe(F~8H<LChM-gA%0tR`Eeq_M7!K;Yx>KinPp-"
        b"{E(E4Zr)J?@#~x{pqK34uAdIHzEJ@_n2#{l?}Y`$DW)@s3|Y0jyzJRV}#mD8f#iBh8B!3HII?gf=6o^V|CRdCw"
        b"weey(}9il~GHtSTF<nxyBp;KAg{J<QUF9MD*h8kLmo!9MXAC|M}DR>BnnE^Gp<pPb$PHrxAfk+R_;4+lE?dw17"
        b"rTVT9H~3T@y!vF$Iu8y5wBwN^s%k=F1g3F-_TE42s%T1JRDX^DWe#<8?v8_p=cODox+H2@<rBjU+FpdJQx8!2W"
        b"3j#t}<$zHxk0p9}1i`o-!&?`g+N%TgrMcB)M+knX3`(nu2f<0q@rD#oZF+gZBZJ0&=aj=K2#NN}^$-~k&F(ZRx"
        b"sfm0xj4j3~5(P$pcOsh&EbLqvqVXY06mg(|Wo6rJ89TT3;1-bMf?=;9j<S!05#^Y79*{TA3UMn^Tw-0y#td{nx"
        b"|(-!S{@Qf8pM<nDC*p-({|+s67a#~7;N8z%Y>>SiEU6`X)C>haxe~U5Jon2azxMU+NKSn6l@6#*v#SHLq=Z*D>"
        b"{IXFMvVK%2Gs74ltXjhU!qOn^abs2O4rP8TcmgKr@g~lDw-{pv@+1xO4|*YV8ZN34)MKo2ap5Ak@^9IXM?h7-g"
        b"(MJZRD<iG{2yXwVYiCO{N{pmj)2YI&e0uOWq$v)MrDCKmPr{s2=`1)#lj;SP~MAsUSWv4g|`0RC+OJ_kGov?M?"
        b"qv=1bbPZ=t>W%2=&xS)llX$ss?6FaEsKz!^%ZW1^gn6^#8=8CoOH`~&vK5&KUijHR9Gm+#1c9Sfqx;Q`9VeLYt"
        b"D`XH@!vQcS<YKCueHkVL0sfDv$?6(i8|(;r>h4Ou2xBx$*<LmwYVJrPL&Bnwz#2iu2oW14?M?p6yre-K3PQ>xp"
        b"D0d%kx>C%sGRVLQooX$5HcUT>rZm+qxKTy(RWOu0I03QoTl(H`vWzl(R(<KqRQY6uAxRbhHm9)cTCOf5n9q#Kw"
        b"5(wsOZ-t%0JWS#LK2fR2NPtcu68gZ!I_FUWIctdB}H30699|lq&WzBcv*$-~Ca_tIP)6gZcx}b;3ucm{)W_zIf"
        b"@xT-WT{lFU)VFr*eDjL2@>bTecdQ8EVtl*C!+Y>3-NX4~KptCDL&GYbZ1Gnq2h_0UZn9D^rZ<JS9*unS0JY!Vc"
        b"{un=8-?8zaC3*({YCG|Q=r-F<sjTJidZm=iHbktUT@_?(W!WzZ{Yikv{0`JYk82Fp!`zyHJ=%n#MGRKF}lg(Jh"
        b"V{FLmqAiMMN3y`50mov-FyP7FFreB==4y5ti#dMZ(QVUVz5mSb$HQ*(?Dh{19nENAO5BkRW5VZtwh5UCXcOryR"
        b"Jykuu&_-N)p6DF93ReQjOR9qCy^noLyG8rcN){atZ6D$nEr_4v=2=+B)NtYiPg^GymQ|hyFVN8=z2e;IMGc*Q8"
        b"Cgaa!8mw6ct_W(4KKe<%w5MBXX$Rjoa$+pu6pKJ0_#-G5{Y}Uw2^H+&dfmZX)&Q@4d`S+=J&fW7WjdXctsGIF3"
        b"Cy5M61@aRfN_3VKW{+d+jhwLLI-!s1ZdCv7U@ZFQ;m?7bm9akMbEntoyCfj?PPGfi^kgsM@QQKxBi8ggvI(d@m"
        b"s0^noWS~jW>9hT)r7gk`+$O^=e_yx86EaTDfOU!-8J#Or9oE#HMAB@DG)=HmxH-#2OZ$Cpo>z)Aol4Jqm0Vv8<"
        b"+2&*fRh4TIB=snDt=h^F82#A1X=9`^&OWUNhq{71aSMMs&CJRh-+h=_l?7_pHxZSH3^9^3?+aRp3TxOZL%!%5B"
        b"ej-aXW~F@*mdc_?_m*U-2LalRcuvy6KzH&*<v%vFeht>qY?1h+Ys1l?j}nqq&h$mG{Ql$TLdGDqOaFcHZl@7`F"
        b"0%<pahGyx5B`aCk_=}9zrB{s#dhm+bB2Jv~asIR~VhhaP-!&ODMOEvO=p@W{gN2!JKQ{`z(e|Om6C%A6*RB(it"
        b"b&>*nSg%d*@^Lg&X;5pGuCj9KaWDV1wDr}GsQ+$s(@KuiJ4IU(DO^NjNndvi{&IM?pLq!ZOMgG<p41e8nQ1<ug"
        b"-E!`sBFdWpUl&?Ve-ZS#<h)#w>=X;8TTLn3te*n;{$U?wbH$&4p`yC4-xgD-RVD4Kuml?tBx7$pyN2>b@kBcWx"
        b"xpl<}J+-hh<YF)6AKvtFG$uIa$ocqM8zjy2zY#_xk`+Cf>sCf>6M8X@&C9hC2xd$Z*T=ka;fl_RdFhRCCm?I98"
        b"v*SAbHx8p%j+~pI#?VKE0G1DIsss|wfGZBu(oxww5<V+iDcnC%fuZGdFf`KA_cet>Eh!QO|6I%Q+@-=J2{$<#@"
        b"kzNZ%;%BRfVsNYCr{Gf+r1#9i%jx=;oyCgoXFyr0EyP$&^th6i}beHw1I#2go(VyY%ZE@&Ec`tY8ojKmW*T2}N"
        b"?ggjioLCtG_?m;Zt;UbOlA^5F!aXii*qLXLr{-&{`nR`h2H3VzGb?pwkWmKK%;x(5sDH`owV^)CwjKpMRfr-$q"
        b"9m<rWhd_gaN*tjI8xK}-(q)FxmMAJ2WT2j2pQf^Fj>8j2PQ?yN}e2P%pPIG}pVhhab_|MGXtmu=;U}a!R9AGj4"
        b"eP!jM0+!iZ_;%Z1UY{^wS;#|rg&P(_H;r}KN5SD&aPOwAfd$R{Ue231%<$w~&T}m<^#!cW)U-m{W1l1P%4;>yG"
        b"dAV=Pg?;huORc1F6HHOq<W)${ybkUhY-SLK8f>)+&*3|-<(c%V({QBI<)8-`dFC_jWNMBVrn7-e5}E*DkBQ~q&"
        b"K#dyRC89MCyEDWoK&O@0c(MaezH+dINvRrI>(B$Z_?8?EuoWO5G`fI;e>7(^G|#VysR|`BwH-Xs{f0MWj<Xr;3"
        b"D*xw7GOpP&YyG^{ZJKK7{s2D4$A2Hn~mTim7<iaU{xn%4?+M`c<+dYNlCX(R?G)J1emvEM7}iTvOM+qh11%CpQ"
        b"4JKljUEC49aGrHyzSS=q&lk-2fi%C8wYCWx{q!%26^Xc;Pa#BaeY8O%vV&ZvZwg9?x&O@GLzK0}a^`ub?5r$mk"
        b"TI`kfz|21-G|JnHe-j0);~fHvtb765#DG#S>Y>;0peBN~VjlT1h|j)1kDCE0tpvff>ol!wYIyJ?Q#lTi6A7wRr"
        b"GyL`B@aD_N`lcjz-IKBDll7Skuhs@fR_VZ1ye$%T&jW<tfEp(RFcFPs8ca$tx*{j@T@Gy5uxF|jz6ny57b$r;$"
        b"9+Q5V^`UQXxoy5Xm+uI)H&Ym2RkRnVuPjU#s@y`kEkZN()%^h-q{kvA^QveT~v$ZUCjJz!yq9&t|-I>2d!3DP_"
        b"|p<negf<5v|6AmDzJW<M=7)BjCNpI7Ob_O5>$0wpOJ<Es$TGYBK&Us`mcn(^?7)Sv4;<_`XDvT?YFGx-np*7PU"
        b"v`efULmyZZaD?nV>!3h(^f}u-DFX$^8dBLfM6U;pIUwG)Azk^krYdODu&h@oiF8JdxP96Z<?pv-1tNA(8)Ja0n"
        b"xec6%a=2u4Lsed041uSop(KQ`X}FZUef&tw;PeX+`t#?{0%@oML7-~Ou?9SuPfuW;LFxg>jN>1q9)J}7A4{?`D"
        b"R|>wSn|A0`XxY*PIL#WuxE=VRhUxJKD^)sSHLQwYD$rAnf0V$4=>)6Ur5BdN_ToN#<#&-;yXZAmrPbx7u3Bb!a"
        b"Ak8E$3yCs3fb`ab>fHAz|G(5|gT1N`xNB>}7j;F-J%#vTD?Z0<Q*?-w2(ePS%d&c*?VfYN;wT5UOvxKAJoXxcv"
        b"%`JLHDp^O`PUl;LN^qvc>wKdOjAQR$>_?TD}dELQqVPDv^$tM<2ZE;>Ig>u0Sa`QX@hJ+4sHV`bv*oyGWPkcVQ"
        b"xVNAhCJZhaPxy3`?h~sS8emCQ9<6Cfg?C2OSgB{Z9$EGoa8E|1Dr!u7;0y^yAL5LVN%9TO44@U5Q^&q&aP;n?Y"
        b"%lOs7WczY}j({PUSP|n%)m=B)K)BM`D^?sR^Vl4F5i5zy9CXDP#dbDrO=G_|Qd2U+cB_zAO+6lJI`ko399sXl?"
        b"Q*H?;!?L)#**K9wla2AVd%)1u^r+YJEsUM+Z7{wSv-&X9Yr3_%e)RZ{lm%(U(4~MiyGr@!2TM$(gf!Ql{Fs2c4"
        b"sF^>VAs~L1{dV?r1xJ#MD<VCZ_QPfQMLA*=Y)t$8*z_L3LDeAgb(<v|1n2*v&BR82e3C+Sz?{ri1Psg##De)9!"
        b"MV5A27;c0(98rSJAK-rLF0N#^C};ms#o@fb3VLo(K7+;QBJpq8+sweM-Xi>zsRtuTr4yxB0+HH7v33CwODx~Pr"
        b"28PSUN!R}WhKSMm*&63F{?aWJV<(Yo6z45jJ%UR!UJf<y7WWi-{uQ2+<mmJ+J{Tu@+K5DgctTdn}!~K~Jt2S!q"
        b"6w@eeN=2k+Fy&&Nnrx+U1FJ*7r7et&b6I{Pq%O*$^8|)&&PB0C+PG}#T%Zzb8#b9ni+t@(j~v$(p*)#mp+5OU0"
        b"Z&oS%!^ZA-4qo8C2_Y8H<i8xU1pmhx|oNXkWLttAa`bUDb%LJf`tINY*&~fYRLsE?#2SUl1U@k4w&IB`UzLM%w"
        b"lA0#z;H<yS!uDB>|2nnX|E&p*j@<B58c^XB*KA`o<*D5M3+4A>9|7lFF|F>!N+wd~aYW^E#a_gBl3XEg8pTINj"
        b"hgo9Z{8XQwW?2t+sGOIeQtHFqh8zz=8E?S84WsU=;}IR^xhKT2^J5R!0Uxm-HhhbB^~q$7pDxKLbjOb}R8k~o-"
        b"8V?A@Cqajl<1|Q1lD66OM+DEMWgSFi(<o)hTH~-k{zI)Vtdb12GIUSpRE7BV}Ze0arwl>Kk^o6xh{=lczrbo1}"
        b"XiR#zaTB~l%z{Tp7`7UihUPbVZ2`@lM^-_m$Wp{=S96T*ZX0IG6E%DS^^q3I!tRroxqC90%4Rs|icJ-WzJThPS"
        b"#p&d>GqSQ8*5%?mK7R*qr@Z{?For;i+(m(P1hp_$-gpcdEcqvj|qH|M8(hHAH<@s`$Yr~YkILt4dyG}Zc$PPE2"
        b"{k>BAP#Q#>v4z3O6VU3*Ea~@d8$Ib1#%AnN7RdPFyW)B<9Bg{emi@&rl=(;EEJH?|N1nvVPu~fa?-bzwy^!3le"
        b"R*9{w7`KIyb>$mHzmfeE$LQnUY1$x}sQ3u^?~AhMEdwcj3@&9j<czQxyOwK$tb<Ztv!G|!so#hYO>Q;1zR_|Se"
        b"%((ev*H*ux-n}RdK<=u2}Lm@_IR(<hYShi+mei4dMbvB#XJ8OLl)dF;GR@M!AI2};X`zD1BnDp&d@!ciWdViJ8"
        b"pf%r-16CE8s6o6-sPR6(mOszwg0%7TcS`2(_aBgfez44*{*=jeo0M9!Igvj{T`Jiuj~AJaM~^>siEPCWmPaBBe"
        b"8|*QkqIo=O_sG2S70-RyGm#C>&yiB>)TJhIWyMu^+}0khs)`5O#Th<(r=ja8>Z-FM2bo!LLW;-sX$KCG{g{<>*"
        b"WQYt%Y)3q;%?n<)?lxk`DbBUR<u17i!g}kG2-e^Wg<-o;ird9MZ=RABc_*r0;6Fco8z&)kjXRSZIY2OoTeAM9*"
        b"J8-s=YW=O7_ubz-Wq`}y<T$3GZ4S#+3qK9F@Q8P_viT4!}W#~&Q}uT60<U*Pmb&uNcFe_fRPHO5zVJoZfgrXK$"
        b"P?^eE)g9G@QF#gHur#+lcmk*~8AO3^l!!z0I{{U*TQy>"
    ),
}


def zone(p, b):
    a, u, d, v, q = (x[1] for x in b)
    r = b[1][0]
    return (
        r >= ((1312 if q > 600 else 1088) if p == 4 else (888 if q > 600 else 672))
        and q <= (1088 if p == 4 else 1216)
        and a <= (3500 if p == 4 else 3584)
        and u <= 3584
        and max(d, v) <= 1408
        and a + d <= 4320
        and u + v <= 4224
    )


def region(p):
    return (((580 if p == 4 else 672), 2 * P), ((944 if p == 4 else 672), 2 * P)) + BOX[
        2:
    ]


def fringe(p, obs):
    m = (p, 11 - p, 0, 0, 0, 0)

    def rec(b):
        if zone(p, b) or skip(m, b):
            return
        code = next(obs)
        if code < 5:
            for c in children(b, code):
                rec(c)
        elif 160 <= code < 165:
            i = code - 160
            pivot = next(obs) + 256 * next(obs)
            l, h = b[i]
            if not l < pivot < h:
                raise ArithmeticError("invalid boundary split")
            rec(b[:i] + ((l, pivot),) + b[i + 1 :])
            rec(b[:i] + ((pivot, h),) + b[i + 1 :])
        elif not check11(m, b, code - 5):
            raise ArithmeticError(("unproved edge", p, b))

    rec(region(p))
    if next(obs, None) is not None:
        raise ArithmeticError("unused boundary")


# Dual baseline data (free integer choices, all scales explained below).
from fractions import Fraction as Rat
from math import atan, isqrt, sin, cos

QQ = 10**7
AA = 10**8
BASIS = {
    5: (
        -463735,
        (
            (-6835264, 4967976),
            (-3696794, 6621279),
            (-646996, 6772502),
            (1998728, 5743766),
            (3892880, 3806506),
        ),
        (
            (-7007369, -4254396),
            (-4054455, -6250762),
            (-1193330, -6876025),
            (1407985, -6420324),
            (3446666, -5089478),
            (4706734, -3063272),
        ),
    ),
    4: (
        -1419814,
        (
            (-6564298, 5681005),
            (-3151960, 6870944),
            (117549, 6346334),
            (2714406, 4549141),
        ),
        (
            (-7092412, -3534134),
            (-4255421, -5817040),
            (-1533616, -6798426),
            (977775, -6785555),
            (3055719, -5924047),
            (4505296, -4387152),
            (5166406, -2298493),
        ),
    ),
}
BASIS[3] = (
    -2461104,
    ((-6128350, 6379270), (-2300603, 6840701), (1120472, 5312838)),
    (
        (-7104361, -2787143),
        (-4328413, -5344798),
        (-1704334, -6625441),
        (711372, -6966953),
        (2773324, -6489693),
        (4299917, -5328037),
        (5171734, -3628967),
        (5252001, -1487643),
    ),
)


def demand(b):
    if not b:
        raise ArithmeticError("failed dual geometry check")


def updiv(a, b):
    return -((-a) // b)


def raybox(a, b):
    return (point(a), point(b))


def baseline(p, i, W, n):
    # Return polygonal boundary of the unit sublevel, clipped to u>=0.
    _, f, g = BASIS[p]
    demand(p in (3, 4, 5) and len(f) == p and len(g) == 11 - p)
    forms = [
        (0, 70 * QQ),
        (0, -70 * QQ),
        tuple((a + b) * 100 for a, b in zip(f[-1], g[-1])),
    ]
    for j, r in enumerate((f, g)):
        w = W if i == j else 84
        demand(w >= 84)
        forms.extend(((a + c) * w, (b + d) * w) for (a, b), (c, d) in zip(r, r[1:]))
    forms = sorted(set(forms), key=lambda r: (r[1], -r[0]))
    out = []
    for a, b in forms:
        if out and out[-1][1] == b:
            continue
        while len(out) >= 2:
            l, x = out[-2]
            m, y = out[-1]
            if (l - m) * (b - y) < (m - a) * (y - x):
                break
            out.pop()
        out.append((a, b))
    K = 200 * QQ
    pt = [(Rat(0), Rat(K, out[0][1]))]
    for (a, b), (c, d) in zip(out, out[1:]):
        det = a * d - b * c
        demand(det > 0)
        pt.append((Rat((d - b) * K, det), Rat((a - c) * K, det)))
    pt.append((Rat(0), Rat(K, out[-1][1])))
    for u, x in pt:
        demand(max(a * u + b * x for a, b in forms) == K and u >= 0)
    # The common baseline already dominates the root on the negative half.
    demand(abs(BASIS[p][0]) < QQ // 4)
    return [
        (u + (v - u) * j / n, x + (y - x) * j / n)
        for (u, x), (v, y) in zip(pt, pt[1:])
        for j in range(n)
    ] + pt[-1:]


def weights(T):
    z = []
    for (a, x), (b, y) in zip(T, T[1:]):
        D = (a * y - b * x) / 12
        d = 2 * a * b
        demand(D > 0)
        z.append((D * (3 * a * a + d + b * b), D * (a * a + d + 3 * b * b)))
    return z


def ff(x):
    return (x.numerator * AA) // x.denominator


@cache
def factors(p, i, W, n):
    V = baseline(p, i, W, n)
    coeff = weights(V)
    I = sum(a + b for a, b in coeff)
    L = [0] + [b * 4 for a, b in coeff]
    R = [a * 4 for a, b in coeff] + [0]
    rows = []
    for a, b in BASIS[p][1 + i]:
        T = [max(Rat(1), (a * u + b * x) * W / (100 * QQ)) for u, x in V]
        terms = weights([(u / t, x / t) for (u, x), t in zip(V, T)])
        U = X = C = 0
        before = []
        after = []
        for j, (u, x) in enumerate(V):
            before.append((ff(L[j] * u - U), ff(L[j] * x - X), ff(-L[j] - C) + 5))
            after.append((ff(R[j] * u + U), ff(R[j] * x + X), ff(-R[j] + C) + 5))
            if j == len(terms):
                continue
            v, y = V[j + 1]
            q, r = terms[j]
            C += sum(coeff[j]) - 5 * (q + r)
            U += 4 * (q * u / T[j] + r * v / T[j + 1])
            X += 4 * (q * x / T[j] + r * y / T[j + 1])
        rows.append((before, after))
    return ff(I), [(ff(u), ff(x)) for u, x in V], rows


def lift(u, x, t, d):
    # Common integer projection coordinates in units of AA^{-1}.
    z = -u * QQ - t * x
    return z // QQ, x, z * d // (QQ * QQ)


def active(b, q, s, t, d, V, n):
    l, h, u, v = b
    T = raybox(l, h)
    rr = high(T, S, 0) + high(raybox(u, u), S, 0)
    J = [[] for _ in range(n)]
    for j, (a, g) in enumerate(V):
        z, x, y = lift(a, g, t, d)
        R = isqrt(z * z + x * x + y * y) + 1
        f = high(T, z, high(q, x * s, y))
        if (z + R) >= 2 * (AA - 9):
            J[0].append(j)
        for k in range(1, n):
            A, B = tangent(k, f, R)
            val = max(0, A * R + B * f)
            if val * rr >= 2 * (AA - 9) * S * S:
                J[k].append(j)
    return J


def charges(p, i, b, q, d, W, n):
    t = BASIS[p][0]
    s = 1 - 2 * i
    l, h, u, v = b
    th, di = raybox(l, h), raybox(u, v)
    I, V, rows = factors(p, i, W, n)
    idx = active(b, q, s, t, d, V, len(rows))
    result = [-I] * 4

    # Scaled upper cosines for both values at each boundary
    def cs(idx):
        c, r, m = point(idx)
        return updiv(c * S, m)

    D0, D1 = cs(u), cs(v)
    c0, c1 = cs(l), cs(h)
    f0, g0, w0 = th[0]
    f1, g1, w1 = th[1]
    tc = point((l + h) // 2)
    T2 = (h - l) ** 2
    D2 = (v - u) ** 2
    for k, ids in enumerate(idx):
        if not ids:
            continue
        first, last = rows[k]
        a0 = a1 = a2 = a3 = 0
        for ii, ix in enumerate(ids):
            u0, x0, z0 = first[ix]
            for j in ids[ii:]:
                u1, x1, z1 = last[j]
                z, x, y = lift(u0 + u1, x0 + x1, t, d)
                R = isqrt(z * z + x * x + y * y) + 1
                C = z0 + z1 + 3
                if k == 0:
                    a0 = max(a0, C + (z + R + 1) // 2)
                    continue
                Y = high(q, s * x, y)
                f = (tc[0] * z + tc[1] * Y) // tc[2]
                A, B = tangent(k, f, R)
                VR = A * R
                # A,B and the following affine upper support values carry factor S.
                H0 = max(0, VR + B * updiv(f0 * z + g0 * Y, w0))
                H1 = max(0, VR + B * updiv(f1 * z + g1 * Y, w1))
                F = max(0, high(th, z, Y))
                G = max(0, high(th, Y, -z))
                H = VR + B * F
                E = H + 2 * B * (F + G)
                C += (E * T2 + H * D2) // (4 * P * P * S) + 2
                a0 = max(a0, C + H0 * (c0 + D0) // (2 * S * S))
                a1 = max(a1, C + H0 * (c0 + D1) // (2 * S * S))
                a2 = max(a2, C + H1 * (c1 + D0) // (2 * S * S))
                a3 = max(a3, C + H1 * (c1 + D1) // (2 * S * S))
        if not k:
            a1 = a2 = a3 = a0
        mult = 2 if p == 3 and i == 1 and k == 0 else 1
        result = [a + mult * b for a, b in zip(result, (a0, a1, a2, a3))]
    return result


def cap_positive(p, i, b, q, d, angles):
    t = BASIS[p][0]
    s = 1 - 2 * i
    l, h, u, v = b
    corners = [(point(a), point(c)) for a in (l, h) for c in (u, v)]
    # Consecutive rays and one fixed majorization choice per sector.
    rays = [(1, 0)] + angles + [(-s * t, QQ)]
    Y = [0] * 4
    last = None
    for j, (jz, jx) in enumerate(rays):
        z, x, y = QQ * jz, QQ * jx, d * jz
        H = z + t * s * jx
        if H < 0 or x < 0:
            return None
        R = isqrt(z * z + x * x + y * y) + 1
        A = low(q, x, y)
        demand(z * z + A * A <= R * R)
        data = []
        for (ct, st, nt), (cd, sd, nd) in corners:
            f = (z * ct + A * st) // nt
            g = (
                (f * cd - (isqrt(max(0, R * R - f * f)) + 1) * sd) // nd
                if f > 0
                else -R
            )
            V = (z + g) // 2 if g >= 0 else 0
            W = (f * (ct * nd + cd * nt)) // (2 * nt * nd) if f > 0 else 0
            data.append((z, V, W))
        if last is not None:
            U, X, m = last
            D = U * x - X * H
            if D <= 0:
                return None
            idx = (
                0
                if j == 1
                else 2
                if j == len(rays) - 1
                and not (p == 3 and i == 0 and len(angles) > 1 and h > 3190)
                else 1
            )
            for k in range(4):
                a, bb = m[k][idx], data[k][idx]
                if min(a, bb) <= 0:
                    return None
                e, f = U * bb, H * a
                Y[k] += updiv(8 * AA * D * (e * e + e * f + f * f), 3 * (a * bb) ** 3)
        last = (H, x, data)
    return Y


def probes(p, i, b, q, d):
    # These choices affect tightness only. Signs and ordering are checked.
    l, h, u, v = b
    a = atan(l / P) + atan(h / P)
    e = atan(u / P) + atan(v / P)
    if a > e:
        a0 = (a + e) / 2
        if p == 3 and i == 0 and h > 3190:
            a = min(a, 1.30)
        yield [
            (
                round(QQ * cos(a0 + (a - a0) * j / 4)),
                round(QQ * sin(a0 + (a - a0) * j / 4)),
            )
            for j in range(5)
        ]
    sn, cs = sin(a), cos(a)
    w0 = (2 / (cs + cos(e)) - cs - d / QQ * sn * sin(q)) / (sn * cos(q))
    if w0 > 0:
        yield [(QQ, max(1, round(QQ * w0)))]


def capcost(p, i, b, c, e, w, n):
    q = raybox(c, e)
    qa = atan(c / P) + atan(e / P)
    d = round(0.65 * qa * QQ)
    demand(0 <= d <= QQ)
    marks = charges(p, i, b, q, d, w, n)
    score = None
    for angles in probes(p, i, b, qa, d):
        z = cap_positive(p, i, b, q, d, angles)
        if z:
            m = max(x + y for x, y in zip(z, marks))
            score = m if score is None else min(score, m)
    if score is None:
        raise ArithmeticError("invalid probes")
    return score


def rectcap(p, i, c, box):
    l, h, u, v = box
    if p == 3:
        l = max(l, (1610 if c < 500 else 1740) if i else 700)
        maxsum = 4320 if not i else (4224 if c < 640 else 4140)
        h = min(h, 3584, maxsum - u)
        v = min(v, 1408, maxsum - l)
        if h >= l and v >= u:
            return l, h, u, v
        return None
    threshold = (1312 if c >= 600 else 1088) if p == 4 else (888 if c >= 600 else 672)
    l = max(l, threshold if i else (580 if p == 4 else 672))
    h = min(h, (3500 if p == 4 and not i else 3584), 4320 - 96 * i - u)
    v = min(v, 1408, 4320 - 96 * i - l)
    if h >= l and v >= u:
        return l, h, u, v


def subdual(box, axis):
    a, r, b, s = box
    if axis == 0:
        t = (a + r) // 2
        demand(a < t < r)
        return ((a, t, b, s), (t, r, b, s))
    t = (b + s) // 2
    demand(b < t < s)
    return ((a, r, b, t), (a, r, t, s))


def qcuts(p):
    if p == 3:
        return [0, 64, 128, 192, 256, 320, 384, 448, 500, 568, 640, 712, 784, 864]
    return [0, 64, 128, 192, 256, 320, 384, 448, 512, 600, 680, 760, 840, 920, 1000] + (
        [1088, 1152, 1216] if p == 5 else [1044, 1088]
    )


def dualbound(p, i, c, e, tree):
    def rec(box):
        b = rectcap(p, i, c, box)
        if b is None:
            return -10000 * AA
        k = next(tree)
        if k < 2:
            return max(rec(child) for child in subdual(box, k))
        k -= 2
        w = 84 + 2 * (k % 16)
        n = 2 * (k // 16)
        demand(n > 0)
        return capcost(p, i, b, c, e, w, n)

    return rec((0, 4096, 0, 2048))


def jointcheck(p, stream, debug=False):
    markers = qcuts(p)
    if p == 3:
        demand(
            markers[0] == 0 and markers[-1] == 864 and 500 in markers and 640 in markers
        )
    else:
        demand(
            markers[0] == 0
            and markers[-1] == (1088 if p == 4 else 1216)
            and 600 in markers
        )
    demand(2 * P == 8192 and len(BASIS[p][1]) == p and len(BASIS[p][2]) == 11 - p)
    base = factors(p, 0, 84, 1)[0] + 1
    for c, e in zip(markers, markers[1:]):
        demand(e > c)
        scores = [dualbound(p, i, c, e, stream) for i in range(2)]
        if debug:
            print("dual", p, c, base + sum(scores), flush=True)
        if base + sum(scores) >= 0:
            raise ArithmeticError(("unsupported rectangle", p, c, e, scores))
    if next(stream, None) is not None:
        raise ArithmeticError("unused dual tree")


def checkdual():
    for p in (4, 5):
        fringe(p, iter(zlib.decompress(base64.b85decode(BROAD[p]))))
    for p in (3, 4, 5):
        jointcheck(p, iter(zlib.decompress(base64.b85decode(FOCUS[p]))))


def covereddual(parent):
    # Exactly two unbranched arms at the root of the given lengths.
    if len(parent) != 12:
        return False
    paths = paths12(parent)
    branches = {a[0] for a in paths if a}
    if len(branches) != 2:
        return False
    sizes = []
    for k in branches:
        ls = [len(a) for a in paths if a and a[0] == k]
        if len(set(ls)) != len(ls):
            return False
        sizes.append(len(ls))
    return min(sizes) in (4, 5)


BROAD = {
    4: (
        b"c-oy@&64D}amHWGVHNf>_)&CP>9|K7ITc$}M{Ki(*rFn;qDCz#0&H+vJ2vMHEL%rEq`&V=u&QP)$qq}sMG^!Oi"
        b"Tuw5IRE}%|MVC4&;Rkq-GBaZ_t#&hzx>P2xxfA<{N<O)#n26L7;p()hhO}77mguUv>aC#`aXmX&lz3A@#yO6G3"
        b"1DcZVc;c;|y4EaXiIv3i0H+ljjd^)pF9G!#$fPf0_cC_3m_XQw&pP*C{0D0dw`y19luczq)RXVNJNA%Q{9*x~>"
        b"jbVCvDMQ|!7FS9Fd*36CQlODwn<gHMjbSFb^9B)sBrA4}n@R0wsAIb%$Txp;tb9Xq(rmEtjd!7FzRCC9$BmEt9"
        b"c1^h9ott4Qz_7ky)(0%dfz_;Bx;&F_Iumj4tCLc8e7ebQbUGaF8xLQoeSwljHFCBg`AfgF9F+5?l{)ZCR&TYtm"
        b"@X4J#&`9|6;~GV^<lFNYMm(oPjsVU{FG0amB705_ox&+j0rbZO%<&<i9k21qg^|p|ZQuhr$yXufDY|L$6IeMpc"
        b"EAJv!(Z|)u3-epfe4oP_~4!H)^;HtNizUMNTZ>I`x9|64D>7{-Kc3C5VaYBG9EA=CpZyoo5|+UESQv&aD1DGGZ"
        b"GYM<Q$XD2rvLK5<~+qt_B4x6@ZvYt_~BPv>Jl;Br7Rmn5=G`B)jAY*JB)UR2DL16dI5%u3bPUj37YI4&;#7adI"
        b"QOP=G;eL-xikZ_EP0Nsb`$Opy%`Jx)%{HrlTea1tS@OB;f|b~kNJ#yfJ0V<xvwF*_<g#u^AiCX?mFBceMy0zjS"
        b"ukiw0@xFf;mpCJLDLN!Qqrl<i1mGj~5XN#b|`6SVECKIGtl)Qq--hg<upEe26>WG?Fs0C9BOxQO$h$8gKq=}N2"
        b"NC_aMkshl(ZRF)j*&4h+;SUSQB7vK-(Gfb;SZ=SpAwkv&`b6ZjDGotJO73Y5WE5q0-EN!oy0ytK1$>OSQzzZr1"
        b"$-5l^#P1AGv@~|_6{A}1G{D1OkV*4vC@fx7-c)4^WUFnlulsWNV(;>#5InzC+M@n+Qr1hN!me<CZQlJXgUhfrY"
        b"bI)0<bfU6$ymLOwBVKZ0Xy8;AD7=S2yK7r4C3?7cl!Nn2Ese2nrE%C(OTB(|V#pLXF%QG0f~&6bLe$H%IbcmK#"
        b"b*|AleTIuj|eJJHlhuA@mTSTCtn7soq@EFXXtM2yl$MTP)P=IQ{$^g_bb9wr&gr0KB?13M+jok5&#H?lzMBohG"
        b"*5plqEfLp~GtZbw$&5%1$dZg{3SkSR%0-$Q)iKf}zwabJqty%9efT|4rbaGI6_0q(Qp%gMVtrB+U8hT%e7skVT"
        b";}r&F$El2yO+sZ$@P|bRs;1*)nK*cZfQ5Q*3OhCDA{!@T7fhj@C}O(plaW#$9K@<#&y_R}8b}UKX4>q%fg{(3P"
        b"h_5+eN#z*s+BI?HSzWms4R=p*0ZL~#5iG(HmL+Vi_6(~&~7ts75$)3ly;n8LLeo9{vYZ?t@6e+^2E`?$i|$A`-"
        b"Y)21i6?>-#zGcY-^J>(KLzbhd5!Crw4AdZU`FqL*S>5#%O}z1HEnn4rDDYY;5LMF_WUD6(L}1S6wpVl}NX!piC"
        b"F`Hv7@7x7%^un#b1sYCUAg6~RI17}cRCEr=*!7kP<INSha9f3KHW21jVdyN_#+l&QP#NDyjTip){4NI4gCXtev"
        b"nflFa*)=<(#2*tZS!fm=q@y#M{A}jrSh%|!rxtVI{!<y5hB7AMBwMGP?>84826afrLq6H0DRz$UhPyj(MnH8SK"
        b"9PpX|aw)LH-eifFF;nfZ$f6J?bAh0Nf+ajsE-^;7_f^;wHWMhQAZ;eaTo4{Ei^kc^1fM})bVV0PkGru7cmofF*"
        b"DG((#Whn?T!G>MaoiO0Fy|ItU=j@ByQ1I#V4*C9t7;c?M-TON4T4!j^B9dnBvA1L?r)92lZ}X`NsE*zwoQp$vq"
        b"uCbO5#Cl&Kq5BjMQ&TjpXvcTQ>#L8$_Xw&V{tGN39bx*evW!u`7Zk723ub1M$N*av5s}sbDOL48S3`@gOSbw2q"
        b"0a(hMWIgBwU8)(+_ojn$e)=_+PHx`36tjwu6Qpfki>ktedLl8_=X#4%Tk%%Y5lWs+3s7C%bM3e8|%izrX80wQZ"
        b"Y?T*VTBu&CSWy}`CCv+-zg$qO#q0E?o!icee$-ts8D`S|qc>>b~FS<960Z1gI=(kG9Eb!@WxQxQ(tELVOFi{~t"
        b"VvA@Xi_k&*D-BKRrYG?=7N*w(1KqQ61^>-h=~!kT<hIHge>1aaZ?7?GqzJ}`(T{|>H;XRT7zMK!Oidvqcniw}6"
        b"AwwCIbF#kUBC_+&oxRKj9?H6PY*(kLqE`r0wHhGk&+$9DIaEc<Ueb&8%2e;n9D0>vuDp7pQhYIL;%v-#&L4Cn}"
        b"E{Vg!JI?eKVd}Zhm8EESsQn^$D5!I?CFz>zK#w7IyoXr3B1&k&g>|+;pSkC{N+Re;$t4DJ^y*Zbu2Ux86#&MZf"
        b"MIT2kZ0fX0DME2)jQ2L2FAM`l7+eQ4zK8g86MBW6WT?u%qBq%TVJJxdkl*#aZVRoQ<q=PujNL>>USbjq?|BwIw"
        b"nJ?F!{@_tDI-aw$4{d=PZCK<cvJ*2~#8>LfhK5}!I^cNPy(fp-b4o1^iq)QZXScSIiAloDnjW^0Pv*n~TFrg$Q"
        b"<qrRCuI|y7rDo55mUYC|0`Q`C6E@5hxB0h=t3;$Bdefp!9nJ7dS2xa)_(5J3i=o^lb0^X+Bsi?|w5~U(Hy3P>?"
        b"<tYoifl7F-KUmB$Wm07&w?56Zy~ds>&&)IeBzyUxa~zhI`lx<hsygRuX$&Lrirp}6fb}i%F!FmVESb#ywGB&hL"
        b"myZ?qEEZ;B}3gt=aInnd4~STR$Z{O{g1j{f7Chg>Y$oj}Cp$h?_RWgwCu|<GI^ZD{bs;Mh=3$nopJ`lE4<mjfe"
        b"<BBczc{1MuQ?(?#Pi+3Q|cE*1>T?#5nkwj1e&Z#;Kqev?tB!2=~WF_&|7M|WJSYb3h)=8b<K=Q(gt7=H-O8zq&"
        b"NU{2NsqH6|KOX6a>_%MN#xuaK$O?VU!1CXsMm$Pbpkj*~&zy2nu7^_KD+!-hRSeeDMzSc6(!17422NocBlY?qM"
        b"_PSMtSlEJnK%CD!IWvu9_KLiLSt_%Yd&xujYcyzEVeJ7Lf=X7Kn3$^KGD(mXtjCElDblpeqA^Kyq&L~nQYOfxK"
        b"_i%a%Zr4Gfx5p1Vtlotw^O5Xjif9?@%idE@1w3G;dxcYkaaO7jGV?wK&mPs;#%+7!<v#I!@QkI0CVQ3l&#gAtO"
        b"B*wo)mg-btg;nNpU3+s;Jz@xi->U{mX`6tc`Q6!nMVQx8gw(=L91ORl&|}nmZEP`rJJ`wQAFPr-#izpm?5ID#{"
        b"d{E8e*1l#RCmtq!4R9(^s7&8$?Yz(F&}oF=v!1p&9(jYhS)MZ0$#FKjKhpsn`}gSJ?fn1sywFn_o;ptIYmXgN>"
        b"!Zpxj*Rx%Kxx4N0pVA8Bx5l(eAt}*+xVH&L%LfJPQMO2mdR#KJ)7p4SO74_;kt!&HQlwnH4s?sB0tzW-lohBr!"
        b"11ZbXtz1hhh2Dh(9Ve!v*)GIp6Ipd-#YtMKDJW-#48gXB&}3mNLkc%Gg|87;|A%3u8G2gPBM9-}U~No+Vk^a(I"
        b"IcgJ`gIdWcWaewnwV}&W_`%J?O|>2fB;2;*HrabOsIb*0yq9pPHm<~=G)?esorg98%A=wJA=1L88f%nU*Tc-=~"
        b"ghIVH1(I3poN3;xEb``!-gDZ47i1iI*nC8M#(=oBGLm$JX8IPSMI!Pw6RdY)b^4jEp%p*(N*5jt25p?MhEoT++"
        b"j|aSYatRV@77%?V;AR=mIftQoeVEumIfd|Z`YPi&ZKOmKXCaJ6dd2rbZ-Cw98l*jKOU%K|&v;nj*i3b0yD!(J)"
        b"gWNfQKV=ErDnvAl>ErYaM#}KrYaJE_w6AbHrGp|88u2+D==*OxwEsAvhRvf3kxmzJd=ryz0%!(X|>L{M+e{T5O"
        b"X3k?zhGlJ$F1D<SUW^q$N}0k((xj}GeiucRsnveCu*e>K)gbekVW({<vKi<cIRmqCW>c1hs#?IjIVckLMmmz?N"
        b"T`lxj>3#MN7?n(7sjL!LUdxif&Ce@T9kvC*;T){w!ll#Z)@@oO-v;a6oyzz%aJ3W%h>|q7ANZlO@=akLLgJEdb"
        b"dU1!U{-w1-6z?Gku5;ELz(`2_m3V9LC(9QD-m+o-sAk*L8a!n=uKIxH1ZD6X^nUuf!OAZ1s%iLIbOd;$&_6LI)"
        b"W2s<G$aUFapeK#QvWAoTer^slzZX!6ncwKB=4$)l7|(pioRE^Z7}-ocqw39`;bJI}Z3%PLP5+GvR$4TN%SCDEI"
        b"RTMiS9;e?f~0COj9A+Yv>WqXG^$Bk}Q`B{TgqJb!ya*W^A62i=!hs}NCF9kPg4njHy6E;(bcx!FKm9q((govyP"
        b"CO+)~K`BfhBxTHqZUW>iv1{D6TsoKxDHsQYd#a|vobuc<E>^;NfVCt`f4Yy2vwS3>`kpa%kS@|xRvJ7!KJ^Jk9"
        b"L#@u(oc12Wm`g@0%KYGn2`6NNkYQn7pX?s%`yi_Fo;>UcjN)v^Q~RRkx0M@SotGcciUQmq%~@1)n0YAoY3qDtE"
        b";7KOkzE|ST@)kg80`s<{FH=jpt|;Bqc3kx-!jMGF>dI3@s0mHL!G>csNe!_3KQSSRj^aWlJ(;I$9#hQf?+l@cE"
        b"X67USwBT+AYi!Z5e#E?5}KJi8F)dG7g233g}|G7K$q6D}|U9VwTWnLn@xrN=0VlD~n|P0y6JpOwfpJD@gZ`0YX"
        b"Y->jeLWA7+Rp~(`Z2Zm`z;u~kjsWEZv7xcsbK(pHk8mHaT%xy;)ckY#j5m^*2+Uew$=qZ_X_wv%(A!Q2Ic9ZC~"
        b"6Srcy3d_cnBW%?aS)af6PJ^=TL8f4KL~$dxa)A>N3T=mW+k9fX1=Ewxs+`s~!8*1&og#BXxlKh`1KqnLYjVd^8"
        b"jiuXv10oE$UvIr5yA4`h(=ciF$`7_nhY!Nyc$wI-nQAedB)vS;RK)o6HM)ZfP!2N#gC<=l&_6^%@=OI+oi9<1Q"
        b"j=L+lyAzzb{h7{M%#R3K|N0RO#FT6<(;}K@pFYlBia#rWB%;Rf_#Fit4&eFCCNppn9N6k<Ig=hZR50e5w1*^R{"
        b"py86v6?3ZX1q6m;+*(Z-_(;~Qhx(QaAscI8N8YlaqcKq(OvMKxKgm++FYZ4*({H;!$|hTc$y+rg2^25|fGcHF0"
        b"(uwch_L$KO=b!~{?XU>=0Eqdd2jhQT_1~<xUV=2nhGm;JY2`(ia`5-DMkyYiIvkVXv(ZXZ*C~ee=lqD`9DOZI%"
        b"6+SvIl^K^$wDoX<l*QaIOsWT(sV!O4Y-J(1(lZE&AVc0q#+=nez^rzThT$|LYTH#1hOS;|Sm}V2LqnG9Q&H5e5"
        b"S^x`r!lb@#M6D)ZbFvx2(SLNtSV~x4K+zE{rAmAl8Kqy2U*tIynABoOQA<AGoa`ha<YLgCMYt%a=i^SL809!?a"
        b"?*U-dsWx)orIkmcP(;JFQL;p0|Xgrx(p$2N!Txsur#lx3JM_=!X8;_LTBQXH^<$g%NG^e1=(u=h!T6hzLKrmB&"
        b"$ZE{y!tNsd#yz`*Hz3QQ~`B6MPRox+KyQ5|V(PSeRwXq=Q~wUa(NO(G#@DdcNgBApFuJ5pkKj5IW;9&@za?O^t"
        b"@EBK=;;3ibi{#Mr<HMgje3W#It2a9ICNXY1voAGSWNs<fG$5Tftyx@|KFc0!Qw37T!)e$A8I%z;;k3qGW(~-Zi"
        b"rM-Epgt5L;`J@njvmr1bX8Baam2Gko;xkh<-PlgRE!afX<e?Pal+l7LkOpc8Q=RFu7^`O{s5%!Z^BHVcH7V95k"
        b"Q6M6G+AzYbjf1Cp8sikW7|VH(r%D$EivQF&ilxy!VMil4iWyh;m1>W3-0ieKD=?aB)S?7+-QNX_u;jsPvI5)$r"
        b"rJqi=R47dpM+U_}4$MSL!|-4(y#e3_Kj<qU6JU@^uLa7}7F(ESL{<iD_9<sJ&Ydr+7pv?6}N`84`42@d!4TxGe"
        b"FK(4$8%5n2!Y@w(tIICkKsBEijmS(e#b<cb&gK_edZCSDK@(P%77e__7705GOYVd*uRlP?Sb6GvYRh(>cpjm3z"
        b"M%YLtfW#MGXY|srTB)<^e{$lgnF#2rt<2tlL7iI&wq<FdP7ZR6Ijz!wgU8=8VNL?xeNJLLY8WtfCW{18K6XDhH"
        b"TT-13xaV>~H%>e+hMLcluL+?Xg0q=N5^L?b5|ET+?$v4XPc(d(OKnK`5bF1_Q4$36B8+B5kO;oahMPEYryrKH7"
        b"+-}_<XUBk*@P+a==h4AD|ikdAOh>xf=#(dm4Q5_NE15%O3#8gDb)9i{gS8<j>UuXOYf9d*9sW}sS@WwU~H>Tlk"
        b"YRg0yi`F<Qnd3oo&%>dYTm|7LtS>0Q{+aZHTBY1Z|vzXJNJkG%%b$7^KPSObT+Viq$ZeS-}!Bym>d@7f})z`Uh"
        b"EwOQNjyKa&*)K`~joiwa0FQ+OIb`Cb5;Cfq^XDLl<0AlVd~@BmS~3RT(yUFxHuZ7KwS-gJ*LEj=Tt7AYc00h6?"
        b"-DXF583pv3Gw904P(Vd~$$Sr0YyO4<0i=7-?_!#}=;;BYN+ayX@a4nE32xOlnq7#!}x;4{yRmA&D^7ieCMZIu*"
        b"(zK@3##ln*j1|(J2!{~|US^0+?Y$_-1Bzgv3uk3DXoD!j@-pA<kc+_Tc6{B9L2;?ho;cqKMzS>OazA-m^s{)0`"
        b">ZaZCW@FYL{MsD)I%gevgT?}S>?nfKaN%}5gi27=y)G)1Ar?53<`|?=U}W`u7sR12($wV+>TbBjRtFQc~m9V`b"
        b"O$dW#2d}4yQjM05ge#P&wt3oEG>2r^w-z6#`}dZ7>6nnfWV3RRihbx+C`{6u)W``73W3HQAB|R*$>t0E~b*y8?"
        b"Xe4+fsh8Ff5|pH8IC(fxMdnzQdQ*m1;tujHaT<9R&WIhl^<^1;o-4+2J^X`LVX<MoR?DGv}(1jzhPe178-0Q5Q"
        b"`6JE}-X)^GhsP2_#rAb30p1d%~ht(Hb8rD8m@{1;@Z?hmE3m>|6+_3UZ7e+k)NCztz;ZTTFuLQ-2K(xkD(izLh"
        b"dm@Gu9_w{4OvrgKR|2eqP~CPYhi5)Cyz90n7N0Qe1%o<*A9O94kpm8x{&P6E&v5H5{4R}OVk02oazQph7uESCk"
        b"WS;PPLKe1exktzV9=q*^IJGDulrHoiJ<r4+-Bn%-ygIm3={x~af<B+9~giPj%U_kof6IW5v1b8ib8Z!q|?_Rp<"
        b"G!AcURUkdbmy+kig;tcOV(zj3Y}HWoC<mNW%_ZSg!EgFppMs<#{Vi%rxnW;ZlFb?G|jF2^40T(lhb}z_EIRCOJ"
        b"FTLu*uDLx2wbr!mBfK(pA>L|tGF=+AK5Q>jMCMK@pM;`YEKs#>A|-d(TmdSECZ11Jp#C{IwB?=nNCfIn4VD{+W"
        b"u;AGgZnM4nC_$Lbld1}qPu~O58p+?-ZaFamc*>L_dK+TAhu#)1n7&=7_;&M5850UhCJtOQq50O=$z1BchCHwH9"
        b"9W65vbY(j<!NcxmT1Pu`#_w&E{n^<s|Bym*K;I54sL07g1FS2`bb6UV7FxVzK0y~NUBkp!UcyhW%8bQ^)Q)EqE"
        b"U+il6edVSoVRBQM3ktJ?4wS^@$?kMlMl{nZM{-F)yfoEpSia4t-OAfQ1H7YXKxjEw?ZxdJF|n~M-gJ0*vBmgmP"
        b"kRSF8ITxFPlhRT)fbjK(c`9<<eWLM2e`eEw(j)L8`pzcTX|msaS}Bx=Ci@Y|FN%+3$Oa5QXd_NwZ!Q97D#NY>_"
        b"W>Pyb-qro`wbL_qKlM1+V@j0)fHB}Nh=EU>p~goFr&pgf4tey?CJQe7O&acj~ybFT6`hGU1t|LA}8<8OgO_r;H"
        b"2-jcotLt4sD!$ND-1+8CjP2?z~ORk(Y=S_+WY@8Bh@Q!ww$Hl&cLwNJu2Zj^fxxDx@UwnT!!0Z3?d^qfY7kJ8}"
        b"ewCAk?hEWOG95_A@50*$no8J=1Jb}Rhwk9j`y380u0OE0tEw@fh3B7`A3eX{?LcwnOk~rqcM**D=l$V5rg9`id"
        b"H2kDjU?LS^WlWW%3_cFiY@8}mJrQs=uSHBM(4x>e#nWTVf+|mJOzL1ypFL1esiJ2D?Hhv6N;mi)h3?Q1f<Ba72"
        b"OM8@DbVcxDsr48u@eb(p@<vmQ5YK)E6JVe9>tibO~fZ;yK$eMjp?FBC-qKe;B_c8|@SNzuAetHysT^4}Px4FVn"
        b"nIW}0E0OLTN!Dl6!e%aI8!59kKP0$Yx2T;as7&CxCbzP3Xfwzt``Vo^#bMo9$D>ef+*8b|%fcqt-WS=Di0$owK"
        b"d$S*MLa~OV@;(6%jMA_sAJtupmZ#dnN8A6zb6WhQd4)7ojQ*h72pq(9#!tW1`899rnXF2{?I|t<h+GurH4)}pS"
        b"57Co$9}?h+&_{mo2$$Bq7Ozvn?bzd~eU3P=VAYDauUE!g<@~B5r+o;)dMn1l<PD(H+5IqZc$`>Gd9rP@f!2=|+"
        b"cCKxSZCC3sCL~Z#OLy*z3pL+#~f_~LmQe?wwlUUeef=??vz>5<|NEld$se(YIe4H#l)1+$B`!i_^6Ucw`xYsQO"
        b"xy3+IxDPa#nQ17>7GxXI5nX%xJ@m>{%&`PB6pIofZ41&;I4WgYqEZ+na0G)DD~`U0(19vGUJ9dh*X5-rl_bqBE"
        b"+BDf#8dDYn?_2dYT-dfoyhh|no3&#<$q>3Bu}OT5hv8p3#ZIcw{VrV%Cx#D0G`KvVw|{GVWJx;JXe!M~iJceEX"
        b"fxf4RQF8%lh#=O13#L)JHPP(3c9CZ%13vUpT^!$>3_r?L-k)U#nex*hiYRWUhxbQip=bzHsi?<C&D7@-q`U(vi"
        b"%gQg5(UYISfj}!D<5D`+M|I|!>r)|DXN4Kt(XIe(n%XW?z@;PnJsx%7&q8hleu!pY#>Q0*9Vg5Jk?ierTm#6Pg"
        b"ptXP4t^#XwHLJ=*5nr3`_JI&fdMLRo?oysaL~QHAT30@OMk+<^!d$w#v9P(ZFmmvpLgCY@*Z(D4KX11?_h*?ma"
        b"IZup^28TFdMp7W>dBB02TD<>W*nRMl>fk3_K-be>SA&CTg7A5TB67^^7QMZ+mI{b{wl_-Ag%lg_lamE$GM*jUi"
        b"=L2QcJgT0S}!5ZJnKW0WNo*H;!*Vtc~^iAyRb;SJs*<zE&Ar29F|aI;!Ow3P0|4TI^*hbvfH<Mqtab6|<RABe{"
        b"U4632Xut%U4EU-GpV%i$^-Qar$#Y>(0eF$QR0mNAMDanm{IP%_KtB+?WB~tQXA7jv2&hL@>QE-OzX&8`4eA?~4"
        b"fq(}_Zr*An++5_!NU@~!n8ga$XTIt=&A`Tw)OIvaGq;TgVn49An-><d_$6Jd&Io-TD^-^56H81iJXVI3dU<1oC"
        b"k#mWnaohZ65MplvKR7x>G>VxoCZh@D-g;N2a5S87+FFY&S~U+2zN?ZKVnQ%7&0Mmh>VgDfdTQh+AC(9PCER$Y>"
        b"-aWDxNJ)lZ*(1YtD93h*ZE=#_S5c3pXEYJyV*}Cngk?QChGg$vl^EO3d*4T6tob;XJZ#Uk863z_<#j{<LFmKvV"
        b"38Z+AN+V?X`E4~ST(9UwOgg^HgChJSH*M{BfaD!`=T*PE)Opc<f?s?%l<AeX8W#B4)jn4WYrVSo-HyDKXHR{P~"
        b"oVNs4p5N@huAXyNNcAi178SAnqwJMrI*|*RxK%?+~c^lR@Sz-oRn)2aI(>-=w_R9ss78Y|q?pZX$YOR2aMd)TG"
        b"1(#*<)Uc($_$7Y)=&7N1wPKwrO`q&Yc4hQ1Jr&jfu6@u^xz{s=B-JaHbT)P4SA~g-4ppVqdb0}5suvc@S+!P?P"
        b"IxWg>r^eo?r%!RDiD0ZFo0&P$#|;aEAGx$kh~gT-&e1K?{!l_T2=bFVHhB49F034!SI_BBKKgv^)Xebe`Fn)Wo"
        b"@_2`-NNC5sg*k0bObVJyhbOz|mZYZVO+rbjwmJaH`9812A!6<_He#FY)7|bDq+^Qni#cGs|tg=gUX`ahB`D<4i"
        b")(2xc0=LJE1BIwabLxL2=8jsq)a7vmG#my~;+UeJa()n6NKOD|<5KM-_OM`eN>UO+g!L$X43RehU`yHJ|w2qu8"
        b"CnjaAzs%;5k2<%8dt4!x%*Nc$hCRpw$BVxNLuy0eTs!eY6*QUC}7+vW<p&0-TO)XK%0**p=&ppp`hEIKeeT{V|"
        b"ou?)a1MKMz+yF!2-2Sl|Lp+9GyY%<Ed}CdhUH-3dXb8e%muemS(6<i3(D}!me!cVUn~+F>LX`Jf`HzNNLpShWW"
        b"kH}Z#4C*pLmLELa3ar?TpFMQcd62c*c~F`xVP|9!h2<NUdAGYfpcQAZ%Lu>{M|0R|4xY++6O_QC47%H{VIv)Ja"
        b">ZxE-^0SzpR3r!wWy3O8SoK!<!<oF^!1e4`VpIea0|y?ZX=`J^xFc>RZ4DMzKGHm)Ij_eSffMPv2qC#+z7Fxf6"
        b"<sWE3gtr*e(lEw5KNK7St05iUm>tE>}mo`+BRZsJq_{A`gT2{~*F4dH!!-hrs!eYg9Li#k9%kdcz!SZFx>YA1s"
        b"0`4_u(`K~p*+xq?L|Ime5t_mvh2$7MH%BS|VcGjug?b{3nmD?8zX^Kx($HTYd@kspa(^vaimR3n;!fJ>t2lb37"
        b"Xr;1_v=vnVz3iQK+3{TUKSP0MN9=gIeSpCt|A5ELKUPBQ`~B$&p6Y4RnR0%<A?y&pkwIa#;}|?j#sh%*sqIvjQ"
        b"l$b5-uHG=3z?^7u6Fhc34nDy>WrEk7jQ=)Rw<PkKFyo!3+4@q5ZA;!<<0fgUdv^F9mvuK-!j`yH9s|(p6Ud`p_"
        b"RTMXkUf96D$-dFU!-UQ`j(YQ*W3D>qLlmcdDsru6&^3M{JdJbAb<xW~o`Z4-0G@KTfTSb{Nr<gESBKEt7CXI*4"
        b"d$v5i^8Q>;=2sW;Ory5GQ%4DP~fmZ%LE`abv_Za8`?Pr=ffl%iJ+-0a}q3_FOs-1?YmC=C4cf)4^rJOLw-4i|2"
        b"m8i&ARL8u{DVXOCxouLXnK{>sIm)6mZni#P#!r)3~9?QEhSlDx~ZqL$~FcE-7>xp-);teO!0qzpv<YL<<h&~J<"
        b"tb2mXvP~zR?xW8H3RBdnQieR-3}j^DHN6pLL6Q({UZ*+ewCyI;dEwVG#DAh`;gLbWjY|#M8eT|7#6A%rC4+44O"
        b"7@Kg#5T@V-#c;g*2H57Ri|6HP)5Rhhsc(T<qX~mianz%xc%8bz|)pYgW^SAiZ}mV3T|d2Y!sET#BIMXNI~kyiv"
        b"ejMI0ms*7-|^Pkm)cd<}M3AEhs!c6oAp}b?!`33O8ICcX)&wA4$Lqf`+}9*Kn<FG1546I#xHCp~!p@y7kD4$k7"
        b"h8G51}Y9#i~t&+}kCPv3=OX_mmo@gJ3#R8hf@4&*-`-Eq)aVm$LJY3@#UjEgyzu?L;npdC5}xv=r|N*ZuWLdGG"
        b"$@0aWK+6=^_Ue}&{M&<+qI5Vsa`ckdeaU`DB<yNdrBQoASwUE)Kigs=qCVEp~hvjug{!IERIiCp#skyevk~<=A"
        b"qoLx|6wJa34ZoV_%$_kPeC(OH0@40F1p8K7GC*ar^AV5%At)dr6K#Gt#7G+>sfj%KusE)l(||@Q8Znd87Kv!Dv"
        b"B<_$|8`#IviQkIhDgu|K+2_HwB$T@11kXWl;!<+X|(Wo@d=!QugWl=+A-v3=W#9}s9Y3As1XgLmu=xc6T$*Cs7"
        b"(vn$$}O;s|aj(MsuX=?mA_9(e`=xH!A{B(B{XEN31XwAwp4Xn3*Q@$_zx$qxPeYiU33RbmsQ!8OhRkR+W@zug@"
        b"L=c|HT^l_8o%jY=0g)zgb(bVxyb4vh29O!#2T!BdQZPolSE9CaO1__tn3A^NM(bie>uj_2L*j?d3KL~h^i6uJ4"
        b"ZIf^~ULXhHsXd@s@-t)KLdqs%+_w%?VpkVZGjcbwLu=|Iv`<>3Vd5ej4{2nZps>6~*o;R0^^s>!53t@ZVQfs=("
        b"rI#30NWrA7>XuhEqiGJ-3<?x@;6JXD7;^JS2=}{X)p%G1Cb#)xxH<_6qz5S%<oF4e?5W(%)*x*&nN&9@RPZ(PQ"
        b"=-yenselv6|z|-HTRMo>46>0p?aTKa%W;PGGVkmFNP5QBXbjd4}+D%m^H#9C%+h}C_oA?AeT^sC*F4%%4Pp>Sj"
        b"-)*SCxIB!c&Ght84-#7={(P&|5nT<S$Zoh@R4Ki?jN&r<_x;DlH31$}G;etQ4jza+CVdTQ_Akwl1D$u4bYlRAJ"
        b"l#lB9omibf~dK|pTrBTb@onu4%;PfN_4K#I~)QGC66%%=}4tRM7e#CzD<?&{0Ao~eMW)*>56Z@yveL|+{+Y=^2"
        b"KcLvWp^>xobT?Op$jDQ>Ppav9HS>?|vRzLUsD~qzgdUzKO2&WmrAHMyjWfM?UBrUsdB*JD0qQ9Pz!AbP}w<@OW"
        b"wXce967}uz-MiaE7}D<n-=6#7-Qys{-z;dfyb6&S6sX?S=kLFvVu2oe?di7JAD@vND474p>iKu){eO;2U(sOq4"
        b"NvyqzQ+CUzX^YnSfmF(SK<9|qf(>V@89h#C&AjDVRE0-^RpE@JhNJ%@$krQ?~{9mpze2n+&w>b+uyqx$?s!YYj"
        b"|va82MGNpSAD)8-#=g76"
    ),
    5: (
        b"c-m!}%Z}qnc824oS{TN-y_k(3W)^Osy8+K)mR_<FMNSzKCF+s@g=|w(1|=#fsZx3ak3A3KNAvfeU{?3cR4I9h2"
        b"*%}H{&R`=Z}*!&yWjlJpJxC2r`ey|_?Q1n&i&=zLv$e(h5n{ni1Rr=7h;(6^j<Tct6;SX@v)*>UxwsDu?i3Wh{"
        b"eODRguCb7Gr2)v7t^)9}o9P++q>vCOqi9(1qGGj&8#x#c}1zk+MK*6({${k&>7mu5iU8tsa`FJ_<gr9(3oePg*"
        b"}hqVFcrE4SdCl{4g>cUKfXP@)1=yWH$CwN5e6f?sft!o@-lO``{XP(}TZv58HSLi9}E6-=20dj6vNwmTif#xZ#"
        b"Ejs+Br*K45xG`gCoOAVE~4lxgFw<hLE7L9(tYV>U?+!+5cCU5H<<8=%o5>I1i7ajw&94V!#&Ef%J94+~|I5zRY"
        b"WZd;ixp(80zNyxyT(msebXp>fb=Add4(dFrSY4|oBskZNPHdy6M_|E4x@tDA8|`9Z0fUO`H^vlR^e@s~3-e6O*"
        b"f1?xuf;vyjdCu|?{_DWn?s-b(#3njJA5~a8B24Q--?QF53IvyV&~#aNqbSnJh#<ozcduLVq;|X5`kRao2Y4=xh"
        b"v+zAByL97ne*APG|nw2MEf2V(5~_v5&p$+bpe4(pq>ow;8k2$JHZi{@RF|R|N7gXLReYDOhKej7bd8hY@;?620"
        b"8J8@;51OY_bjIH0vjQdoj&7!(#rPGY*cRpZp#6?!7dxe6{B>s6KV_wY<ZOL&>&V<IN2o@dV7-w9yK!h28i$2`!"
        b"(n0{TQ$8<&dwOS#BrjzLyjI_nw>r+)5>q9XQP(HxzbZ>&OM$H=U0)hZx@6yD-VKu9i?q$yAhbH`rdw1c0$Yf;u"
        b"6{icyeSFtVd$`B`Zt5q+%PWCR!6o6yO0&PNH1GrTfOTk#Pgy}x#}OF~qHelg(TkNs(+o^J%hhjw507u?BBa$rF"
        b"wr+&nNHb)Z8qL8h%w^CX_E`->eM`sZ0L~tbb<m%YO-RmAa#W^)JU-Scw~NpPpxX3KHY_Se9m>tjF9MU+TO#xR("
        b")e!q#`ZvZp#osVvtOC8W@i{#`|0ZyYq5idRtK@r29qnvP!=fG!lcNXj?!5)mZku^ch9skD`-XE@OL=#z5}$kUC"
        b"DHV!hm#8e}4dWc(K$XmUjnzbQr|5XfKy+NJ9|m||p#ae^{k(}WFzO9n9sXJMx{y`%GFJPNcvwk?F1=4{KRRdGL"
        b"|>L+(vwke%XvF#BpFN=~1qla)`M%watitg09Q$r(nm9C4W@x%lilt0znmhp5###oZbWttJhV0vyt7rJ&TFQ#(r"
        b"baCp(Z-pKF>&g>as|&`hxRhlIhZruG!$F)*MOoTK(=YjTM)S+X6y<Q?8_84}1qi{_Wt~FVA{ef2c?+fEQ%z48*"
        b"XL=pEw8b+8OTi#pokVO(Jz+i!hpr)AbgP}97ESZCjrvo!hk(uEAld2RaT*7usXDLV6YP1tLusplLUaji(rJW=n"
        b"FwLn4F-pxR{+5?=Ba2VN^W?`+s4PUhPbaoa851rPF5x&FMH@4yA-4x-7q01hRp0GG^I|qfcIwpTtKu(2MVF@fU"
        b"%MR#mtx`4@vO)6+}L)h4PoZi??Jp9>(N78x&xsrQRZC^XA`7i}mS4i~k6r;f*P@yN#EqM0K&(*Kx&_+7r;x4Hg"
        b"GJ)<-6>}9C}oNQZ1e;Hq=f`|!odg`<CdMg#2OWnMgxLy^K1i1p#qOW~Yw>^_#<kpEny_%W~`^hxYyHF*FHAn$J"
        b"b3n#lCW;6O!`yhmK((DZ6H9t-XxixnA#H4Q*ShaD?}L`nX&@wpuamqR$uhIH?s(?glW5!`Uobq@uC8NjYeY~|>"
        b"AY$7WXitz4n{>dAhVIFXN#24EKKx!8AM|sZ!JHqlv}bUs_0Ei)uT1&AxJbzLlnCk&4RUy`4cs<UyCBN;R4;nR|"
        b"!RPND?<miiif<%k#sunu!qc;xBwhC1t4PBc9-t5waEeYy@XB6i-A*W&=#&<As9^3g3029+V56JjA+!W-Tz_jat"
        b"DZVd_BI!y6;I+&7$-Bngla5Umaz1n21$Fk~caL$#H#0+@3`<>^`+p_WHiR<5i|MJt~EJw3U!4RhgRnTjra4ML>"
        b"_le21@%|vuHfcr2kiuz3kO7AwCl9E;N%nG()+gQ`^$BmZbH+08Ok72V3_GY(mdv?y62mn@Y1wcJCE(HxHtvP9h"
        b"CnV^Rt*FTno|p?|9H$<E+!7DWNs)t-LW3u0K*=zIEq^IL+9J!2-{{Sg_HskkyPaK!HIt}@;H#=)70$cea;<B<T"
        b"L;B*_f#yoZ|}P`)p56WY1daUVeQsc90mx*3nI{0@V2TD<YPSQ$sKc#SuWeYk^!V;TDH=17vNXS-vq~_%=Nj7Kg"
        b"aXg`E&d^rSq|>tcUYi0y0!be@?seUIo0LpDNy6s;Z~l_qyU2&uOUimWH%uQXzd_f9^5p=cJh@6;{%4`-Cx`1a-"
        b"ra-;qvLpc2RXxjL$i&$WBdH-#O`JXU)Q%vnU}BV+ddm}0fB7=#tryv_Njs<az4Wg4gjs{^NG02pz7Ogp+~cD~{"
        b"g)q*K$(pH-4-d;cV`AY5a=#P-@XyQ+sey}MFe0#PcKMWpb>Ymoaw-1aYULm+kdBpYL_s8i)kAu}P=GynEujDwe"
        b"wDkF9;7#ia?!S=#v>6Wo-YulX24!%EgtuR!;RWF$!lK}B#4ADKLXvgAQDca_NW=_iQi<-1Ov!x4g@jtcUek<*;"
        b"%hA&R}pz%gFvuLc0wgyzPsXxJ~c8Z)P`zsp&lrr-B3C6zP7Kn0^Z}K;vsEHc}>kU7MfH-+DwcJChdiFyW<nIte"
        b"*Bh6RBRuL2Q}GwC;`9M{z8sU0S0Z%YlM-BJzl=>RS|Mz4sDV%>s>-PHr%_EFR)%LPfJ>%-v^P3=8(|OO=BJ_yf"
        b"S4cNO~LByY8i3y)Y+uSH=NrTMN*&t-65MS3iIQKoHbD#H^eMir~kV2dH`14`t(H>K=<*nQ44#x)P_?pcgiyu2="
        b"i=%&llEmp0;ZCDQ?w->z`?KDt`%|f&)%o4)(BB{~p%dchlDs2Vk0Kd)cVl*i?X~7$AN(#@<!EGM=!ZWjHDY#6@"
        b"gJ~k|mT2=iT+&!Fgea2pNS0Q}Mi|#62=t)k*XM(*3s}3@pi`?2Kk!)77)w|UAf~i<Xw+?3(ba?2eA|tdS4cu@M"
        b"=bWx5ZNqC^+!2oh*^U_gn{VW%9t^{B3o^G5&9)$H#{CPW~I7;-zbWjK^?y9)2UL#{!S2{{y2v6R$fXgy-AhiNr"
        b"vZ}+uT^NG)W33bD<VI@>9$XF}GVI8KUz1mU7_jM}^wRL0WCpr-b2FM(cZlpQoE&$!c{aRg2QPG*QH)G{r5*mFY"
        b"0V)P5-qmgss@Z0YRU;HNg06}V|YSyT}p_eWDSd)?%?ktT0VmK(_Cx+eA=V_!R2PY*v4!=+JIGOXV#lu2)+%-n$"
        b"Mz^qf#A?j_y$@9q@<6X*5rMz5BD!oF~{ykVgwh>s_d%@cNh~yt#0}k#T8p>_2SPtW9ZmBxy8#$8B{3W@OmaS7{"
        b"5tS~H59}|lK@J0sKkUCWm`^X`m3wd(>JR24R`Q_avGv3=cv37BRmWfCsx=3<Kknl`M4Jcp(4KU2nww1!V8%=4z"
        b"BkmTL3AoqZFGCV)iIj{*U%CY9FB;yJE)ZLk8=2qEMfm1VfONVflOK7P8Zy<iYWmm)su*t%;+&9{AD=Jz=lgUx@"
        b"XNzV*`eU(uTpIsGfQBdbX!z&W0w%JSJjCy_oX=TJCA3p_-#jy%ANdvE1@NSGc!9B*u~4AI(HTux=krTg_&vb$2"
        b"-C8Jb;?p8yjSZ!v>@6fIb|b)eSX9=d~`MNdiQu{)yUO{pn$<`_0Tn$;cyT75M36VUNdJdQRbg4FgG8CU;KRGJ|"
        b"!<#7_mJ{)pV(!{eVGX?@St}W9P2Du(*t1TrHk$Be2XHDh^*;<bmr>oRW6KdR%rafA0100lVV!|CE=dpA2Q-VLn"
        b"(A@o=(Js#Cn6+Rfc^&y{oI$BWb<~s7Vyn_sALYn9`Q2euxY-qpuIpqK<Sut@brlM@YpF09t$o7YKUE(mMHCWAa"
        b"L_gjIvVMYg>&WtH#rE)k(ebHoRYeVJ)}GOQC6WG-t_b+-vavPK8qZpm_E9ubxohY2^IqOc4@u&xB2fq8)`Mt9a"
        b"?_9#ku~7<t`dzvH#_Ji>nMJOems-5Umv{O`ylhwcpehb)D3<^3`6*z;no2L-$g>V`~cS4*OPtI^1Mgm}actG58"
        b"jT6`NU!bm}ph-zO2>BVqJ-G@a)$=HZysK{t^DndF%QZbwC+s1352RYb$=t38^v7ajLcQ9>X`@<Qdo8oB9%{M*Y"
        b"Rq%VKGn7jcFwg7Lcf7IuyzL>_DXs0-_4565od0{yoWa+>WgsSS}lR)K33V=*A<Q`HSttY%eVc{N+6F3Qnz0mQX"
        b"E?tSj^+^gqAeOspMReB6S41hL8$Bu{RtuWDRx@(pqjqvS`9uy4mQVEY3E7P1Lc0iqkR)Z)EkMJ@6UMpXlO77In"
        b"~z>wO-jwp4fwHAG67c?uKrqeL|19+{haT+FkaJQ5s{|!?8jA?@KpSw@E-4AWiAKi8`MR-{qrW=ye}7ib4yHp^c"
        b"$rYE~SO1)M6_cf3d;Wk=Au9Zy`07hSBhYSB;aE#`ifWn?T2I_EDi_SolSUx7?NGth7Zc=)kE6_%6lDn^TvRN1t"
        b"}ml%a$~*P>H$ywFW4WIFAxNrYKlY5KMR0~T+Kkp(Ktdc!%FV?5IH>Py)vo|Hor%a4MAuU{>Fg%ii}2pp3_Ts+K"
        b"qb4&k03|}5frPMzD9v-+w`C;}^3=wT?pW@~>&)z>j6Y_2e6>dBRsIm3hTkxBW-$Did{N}e5c-xz53i;#Pt5<>y"
        b"_c%OLs=mh2dm>jnEw>u!WwTPIoI)iOt`9$j$D?mXJeJWH50DO};7M5;yMto3n<UcdmB@v^)ZhU5+b!I<GT%k<1"
        b"}`NCKzt|}S(sz?&cj+(oo<=K;$&J}2{sgP1eW7)=z}=x33DFPgSHX!@Li$tG=wj<mQYa-&u{v^h<JB|1D;hqm="
        b"~+}mKpRGs#rm4bb0?i-<#3=r0rV+8Hv-kD&DH&YvY$9;yrhvh$(-39nC9xE5i1Z-V1p+TUN1)Ze4GKl~HXAylM"
        b"%}eOgr`*+r*DEeFY=tK#Y(kC^Vt(kXo-`^cO2>n<0|1Z&|qU7*SPC1-%_!HR@neyr56>MZG`ZK;YPI9EwfHSxt"
        b"8`lQS)sv);{K@j;7ew3z;&hnMdxG!2X6ZLOfhesY7d{50BY2rsmqsaMqXf$VJ7D)K(Bh2p#FTtaR1xrT7H#A>F"
        b"SGy);9ya-=9f#))<1}HbN@=?j@g7EHdCTFQTTwI<*+kQ~iGQMPrmXdtxs$0I-k-1fDr3enUxRweY<RO>Qc?0CT"
        b"FVNIJ@uk?(fUiPl;vp3I5wi>Xy1anxH?^@R847=y(t-YOMqENL;(wgnwtHaZQ5NeABgC_ZK3n1wQ*G%nstPDwe"
        b"1k?jc7I$5WRGY&9sX&DoW|hP&B!nwv4Y=AZLD0k&qr|WNDkTOSu~HbZT|!Prao#;Gy<06mm6b+4{6@2RU?wOBT"
        b"v2ps3pc<B)PJkE%4yR?2gSL8byrzr6e2w|&}q;%DbSuPbNitFQ$*?}e(ie%&UwF05VF?uGUq#xHTA^zB<AY`NY"
        b"PO<qA+7TPH*41pH`S-cT!jtis`%M}EvM1S$rl~wt>6b0^<<xIDOf?#64OZi_))4JyyAh>yU&*{^Z%VuN*;L491"
        b"@ofVn9mY!_ii2roX&B@s^@$I+3vJh-6Qw!ITkssh1#rPFEM^7{oK$#TOo`D1%qn?}2z(_<yyX~np$!uJmQQyC^"
        b"ga)88OTb{Vz&i+^u4u=0fRT0R#!#Q;DF@6!KPV|Nn~nCApjSXj=~aLepHzHT$*XoBj!ggwk6aY>wQK}w`LZC0{"
        b"$y(?$C4Av(o0G=IwPlVYIB$Tk5(v<(J+de^=gcisf!$q8=h1hNe*J(pz>#UMllzh-N?#K3dS>O`YBpG5ah&UOS"
        b"YHfI*_|6b~U`_qzgH<tzPem;4(4)}9cewlX0tn5&G57Y<^=5LMg72*x4UaBJ*1!%D&Pf;iVB*8z-%fQ4<9C*(A"
        b"F0@Sp|=egYogDtya`(C0|B3dq0W3h5777HAQTbyd$?dGJy3h-GT&i&1ma-9|*b=TI{ci&ldRm!ccM}>S#sW7NF"
        b"cgs0eB;MmZ=lHdY>UP+GdbxDNJ$sp_d2R|u$}K;+;?&0abaK6%==54ww)f}qPU|P@DY*G#p5k4j6t>Bk+`Mq7L"
        b"bsDsc3x?IryZJ=vWe~!0IGsHQ~seiDW{)OeX3Jho_>h+A9QF(zJ9%nYqySdZRun=n0SW6pd_-5QWvgYx(qIZIA"
        b"Lk*!paGXhe}k4@^7jg;pE_U6cPbeI&|Zz&vCtu>TeiWdJk~e#rH=q@BV0OWtg4+EJ09KqHbL87-ZMFiS@;j(S@"
        b"GFz>t-ObV~bvTBPCwe&$R75!3638UM7~P-{K(|5W)8-vbxH+Z<W1tJdDFhqz0-!KI!+go`_;-CmXJosT;u;@4^"
        b"C3b#J#1BFge^VUTXa?*OvN-<PF+a`gdH!OzZt04}%9bHLm)sm`u2%Z7Atj|*OJ*XLa$VV_rk>&k|0Ssk^dKtEK"
        b"qsK<40dR-X_GALlYbMU3iu~N$tE$=)v4OQesaOM4xq%*Hb&l?QPEb!F3sJ?B=x+4b#rl=O>eptcj_N|nLuAjl="
        b"Q9mn@ye2f^iJ8}kFDY>z8g~Ws!S)h=5_i~XTna6Nwp@%0}WprVO*ibYqv5qIzrMDo~k-(M{1k5rIPw^_?&Q`4^"
        b"N19r^xAj&AkRj1X+c|3HgC+RS;BVF4Wr?UW->fWg2BV+m`W?hz5tsm}L`cG$A=Q8dB@k&zkmy0i5xI!6dl~@1v"
        b"ws9vQ}`mc=v|7?3Cc>Aq9~AbLdqwdl29VhL;Mg(7N8fNX7n510kSoxmd<rYdf300@%p_z)8!8=Wbp@UJ+Priz`"
        b"ZT~WTew)8JAN<hd|EO4l1*W1m%AoNdFt&};DNm$Gl*oo++4YLqc$IMboAfEc)eIMgfJ$nZ*1u7uTR%li4bdX|;"
        b"M8r>pjN%g4Vh)PUgASM6W3g1W0@f_GAxVTIJqy6!a=GMbu*ADll0qS`n=jpb-U4ndWo>N<U7F#Cyu`W(=#VabF"
        b"AN3Aw?X^&L}v3SkHV+<95>B>`Xszj*5Tc$Y5S9Mz?$-Xnb7o?7vRlV+6Nh&*QeLK9SdW_C$TDFZRgGsz|PW9pY"
        b"-wTCp*{S@~NS8`tdcszE05S43sRz>VUAF_D__R9@?p{{wz}LxV#Lu`<vF;k!pe2wi=>rnjN^y8(HpL?Ioq!8$6"
        b"$*?YgOWS5@cp{^@;4Bna;cT-ep%@sI+7)H;L6;*<6g2GH=O9jYfEEC-68bQ|$o;$rsJDHEdjG!_5)Va7b_I*R}"
        b";!5E5L>p-HJ++y~jp5U^sGEfEs@?d+yXMbjr$FmtbDcmu|9k-~R!?SJ4C=;h0JupifU#v&_c-~&m%AA~`p9g%D"
        b"rk6S$)3m!32M{x=_NW~-(ZuGI5%Bd@dwukq27@nW8)v!%!%*#}fW}_wA#Oi|Z@^l0G#}kEoM@l07=Rs^Q?xO6b"
        b"fAg*SM77Di(VL_&DE!r9ZC)V3f#VGa1-a=0JK*Q#j0PmDMr_6chY$vWmZ^{?%MfP7f9|<+ZION`*Av9WWp1KD>"
        b"&KOBDQVBC}LDf$sjG>%vF{HAv27sUk6)n4<!frQEvMx86RGqh~+`I*vsvfhr|1JJJ?i|4K4gmr_)xwa)FwMhLb"
        b"6%L=D@+?4OhjN;cfqT&PNWVfla!p*#b{7vkEg74-7q@WMm|GkH5g*~VA9YDk?~<J-!uY?pCB{>>@HDpd(USDZn"
        b"`&{o-5#YHRna2v9|NDDgzw)M6-U6~BQZ(&3E1&6KslEOk8At?JWqxpZH{^5uC1h$zTd`bQ`D;31!H&pROa{t3D"
        b"W+AD+&koxkswc_&kKAwyo~oH$<V{Hjo@RFc>8~nh*|%1@-LxWEa%>eJE2adoI}AYDbfsJ9_nu(NNT6M3J4KP~F"
        b"wx_tAgxVB4Y13k1mL`a1xoWi7Q(asiwkes;C)*xx*6Jq&-v9dywes|sl1+CT^-ykyBm)C@3k+Bh}Iq?ggjDtO&"
        b"7PQoY};&2<gfj)c9!@l$iz`Y}3|`z?JYkmf9!_U&B{zg~qf=oARqd0K$Z?JQLnra$d{pyjM{s9Sr}<oHqjP&Xr"
        b"{+GNstW712|pt+vLF@nPtdmD9#?3}st>Om+m>>afCN8E>T#hCe|QoyEb<kJygfjp^OqGk4m`+1j<&2{42zbVzC"
        b"C&H2qUO*#!yT6Vs-p0yW-KY#*_eH(6w%9k>H37yV|m=A=qREA4c@YA^<uvZ&vMTf@;(_j0{IoY+B8V&L<G<MyW"
        b"0RRq*FFt}Bvqkv$Pnj8lrP_o_%+Tq)P%b1&;iH^{YEk}kW=1(vJYnhW`1ISEU1s+3VP==vd)0fX;M{$e{^i5Wn"
        b"`v>`j${3}Z54Fov#1#4Wr&~G@$*grZor|Q=cCf`{oJse`a8CpACj#*mwRO4I@Mu$eoQy=TDP`y4PkWBsUX_WnX"
        b"<%tO^|tNp_LbV@ElGr7?axOV^QGNPH|dpu9g*e*m2u?k;gC6bk=jO<HS)Yri7SIWuB&UTNc@1_k}Zr9t?SU@wW"
        b"4i{{WIRIorNY3q{UF-b2O+=B%1xNDXi;(sT^H>y%A7f!@k&yDO?_X3@;=@`P&sTYVbLuTktF3n6o2EY-i9vkdj"
        b";5SBU-Q+y70mFHp>iJUA&sCWAxJ(e^DGyi9d;dHPigtgA#U<ZOC8f@!Y#xd+P5Oz0JPi9@CnPJIdpESIZ9&4;J"
        b"W9{Nm=he<>Eh7uP0_5JQYv_czF_~7dRVD3OYM8t+jkvScO6yLx_o0-()}jM$l|pBqmfB3ZDc*X)C&52asuCAf("
        b"ec7gMO?K(78HKXW;k35!*YFmD;BXXV{HYj!7}8xLdR6oTlp4!JxKJwg=(^VI$YxGO5)9B=BB!E`k-wS%z8Y1K%"
        b"MFjlf&}#A?cv4%!Ri#h@J#-VZA%zTZv3@2(=M4?aoHwoua*bs7VB~ps-l)Y$sKlqh=Se2HOVfBQl~+1gbD#&`C"
        b"8Bt}^ONB7#gopFW#t=!}liErR<s6x`_qO)+R+p$f9KDKv3Sgw=dw%p~8otu7A6r*q6E`st{L-gahk$J@O5uGy`"
        b"pZyRK7>TaxzrT%YvbT%W&0wUSut$UrJxG8l~+M&dJmT?eN@@tho>D+Chtvn2{DaMo-8Eud2_QgrXiUrnK9>HSF"
        b"3`kjQDtT!!_Zu2?LXl+JN~p9^RDvw!ZP3Z(Dmwx|w@x`?;PYir3wOIAUv4ojT)Bv1_czMOt$xV|;h@ieKa%}{l"
        b"d#s5)=8`oMkN9O;yPA21gcWa_jn5)bOJXde3fw3S%CD!AT`0ssR|!ISj|7m8>kd2O|L%v{=;_y+@Rf038CDH_q"
        b"U(qQ@HR;r}?AVJ4EN!zxr<a=I_6qZhzO+U(Jf1Gx`T9p1J)jm%z_0wC^Uf^9S>0c=#=il$mpj@4uhTex&#(Zd%"
        b"H3f3*2=`+qCOJSP"
    ),
}
FOCUS = {
    3: (
        b"c-r0BZE~b27yw|nN-F70x%rjeNhkE2VpT{v$C$LHat*ilho{~50}v6vIz3Z0Q?V3OXwb)3Btl5}@bJKEPC{BdN"
        b"b&6(E|5?v%U~D&RTV6DLs{kbB@Pa<Pz$Z@p(?CPDMhO+6ZUA9Wjp+BI($6B0vm;?J_{QqeEF9bED0OjC9^vytR"
        b"z%hma;5hSCRh>`->unRi0DFs4j&SD=G`;D`8XA&`L{vmg1$)30XI?sj(<!wQNq9sZVG49Yb~E8K)8wu!aH}&eQ"
        b"his#59_+En1eZ8Olc0-A&^f`-ZbpFN*zU@sPjeOyVt7yCy#Mwbh(C~V=9%8wd0u-1GC_F#LVOj+`e76sQ=2x*%"
        b"xIyfKNTEl|78cx*Ia9C^Z3hX`cUTwQl3hDb)U>>v359}5-m9qu)uE1V$_vori+U)myIWTntsmI3~2SHTOODe-9"
        b"_IMOez{5}uQa70XEuH>+rJYmS43x_HeZpyT-sn_2r|or|mVr}~a*BlpQtL~k>a^5yrPTI!m5M+ww3=N}s#Jkh0"
        b"R%}aMXAnttwXPk_bT7vmb#nl#MYOHm1Z1U+Xb_oHCwMY3-1KLNN($uZuO$sVr;g!vRS$RW7KABR(us-C0wW?v|"
        b"GZVe^YkV3b};Q+U*Df2D5E`iT|wN*HEyD1Ve1`hDk||%L>Kabrqju#r0OjW{qMj@Jk%4U#M7q{|;<ntyu9<OvY"
        b"U>tfZ_8v0m{8!y-~#4-_{}@%uZCXzk6mV~fTHvhzB}`U;MDEI<wZh$NR&lDn0X&nd}eB$<ArT$Eh=BFUM(-<<H"
        b"0mA9$Jiq&Tf-+9A;cc2&zALj+b@2wGh+$fkvht@FN>);;y!3Bg}bj)97XYV+CAtxM*>bxXb2a@#)$=yhD6qDWf"
        b"JSCYsHe(qF6ZpHK<Z@QBwHit`7fNme$;GuK6IW#evI_-ah*o30P|Y*Q<$*xTZiPe7BPEh{v!Pt?w(@Qz_j6<yY"
        b"P!rW&Lq?`erp$b1HZ!oC5|Jf1sf7<WNAO!Nw8TX7(UY%4C|3#b0xucFk!#i{NTbxd+)bpmS)ax(T@G@*ZQToit"
        b"U0)fg%ACKK-o*6`I{~1D>D7T(os!)n>1+E4&_4vkJ)agd#C^Hsf)xd#~2fovgGk<Oan<xAi4%&AeM3y9F;Jx7C"
        b"bWv*7k)&aGy#w1RF~p(YYbJ#i*+q0!I0Sx9YAYm#dBKTj={-Nj}R?O#k3H<-<Or4n1MVxqvdM`{+4_CXbH$veK"
        b"-J=AkDy!yZsbM2_$DDtA+laAk|E1>ESs$POxCZPra7Jk`%PY$rc!4p0fAz0(VMt$~Zb&_mDWby6q$l5%Sw9f%q"
        b"^kmJDtg!-PvPF_CG?>wv9Bcaw+RTxK{ENMQ5K1wgexa3xdN_EfPfwY=z0GddKve^$=2E8}-_3@g@fNQ-2ER>KM"
        b"fD$9NFMYvNfTe>UMz-nxaIcC3-V_@p|<~LMDMoD{l|Pe?Uw(+(AdyFkZabe<u3FC0iHPN-z``#cEp8l5zOxvtL"
        b"++NA-YKj=zQR}-AlHc6pYm+4Y$*VvzfsALjNEDz@gz?Z}_0@tl`~C!-3$+3vRt&O?NsLe4G(nvtWLMuNSPRZt%"
        b"prH1#DO2{t3adO>j63+ACC3f?CL^RwEa)LFaCZqhCf37UQkCH?0p3pQp@4UQgY<lqJK_+VPF&6?H<7DhHdNHGR"
        b"d?^x1^7WUl0u5FfaxV1s^;gEfyUq#09`8o1@INS>-`soQ4FM6A2Xt!p~qRJ&d!YR*3JEM@$9KId3cg%4M?`PBB"
        b"&!%2790aQH>qVUV(O^GjfIF}4*H$!B8tBc3dinoW%z%fHUT>DL>*aQ_+=!g*P}6tF>4c3Pdo+%%v4YL0nudoXB"
        b"-4a)apqDK^6kgauWgUZ3e!p(g`uuDI9<}V`2n!oNOKWs7B>@~&8%lAwjdfpE{VPmMT^&0N<zvQaxF<XoN+iDc0"
        b"=8_w~*Z3ea^P-ZR;i5J`xAQ>sUBVhw-LaB|MzS*B%30N`CPMvi-R_ns1tt?PgP1w&_2BLfhP{#*X<-uNyN}!c*"
        b"Ye4n*pJvEbGZVsVqMAjmt_7-HWD>f0MGb}JT*JJ^Ol?`%EeO7I|T?6e%E0{enzCvcEqp8$9S9)%2oI$xFHW6+K"
        b"s1C#SZg{ARP_#eKlv5)"
    ),
    4: (
        b"c-qC6?RKIt5Qb-NX)DNwzg!fEy&4Zav^l*R|MWKZok@Zq5wYDpd!&*;h<TpOgp`PPh5RwoZdalxpQ2#0mW-i-j"
        b"gd<zTFV9Q5Vs9CHRUOzPL!r;f(H8F>njd_B7O2z>Nv5#r9H_FV=OVcM8UYG)*3=LY^XK`$$(5vb?Zii&*@}Y+F"
        b"CPo!ul|Jk<Q3`w9@YVy}`-$bxjQ)kJ3sG)LEX#WtJ~g<y2Mjn+-K}N*ny<e!piH98*gL$1jWujZt7JRdRvPXFW"
        b"ySolfiAspN<~Z_a!BsWo%Q8A>v$s5LP&a)ws_*BP}7)>Kv8m>~N2Sno?5d1EtQ&B&K&BEG)X`GSZQz6e#l!{vH"
        b"o5Y=3bWy{8PyRk7meL|9v6#{nAw&=>bmd>;bu(_x2#uak~NzTC<S=FK{jeSwo&Quw*sA{(xsrvlHq2gIH@v$VI"
        b"epZ9fy5tRs$8GyvMSoS0P)7wt^xSvj!^prlxfDWO3v)ZokZ$rzA$Ue+<X2H>VoBEbOA9&frGuPmq~=yj^}Lq0r"
        b"H>EJILm^V<4DYA5TjZ|iU<LbK*d!IVPgIAF6`F#PP_`AX9A7~68L|l070t)WOC{tfJhu9cO1Arw7b)3W}yuhT-"
        b"d1tZSO6-zt1hy^~^$bYoUr-Say&vI`9J$3mB+ckmL;(QdvCEX_DL#q3i1!4es4F2?eZ*GY$QMgf04fdmA}GN<3"
        b"kq#F)xr>Htw%$PPv)ALKVtkaDtd+`1y*3$%rXJrMJd@j`axl9i5WLWRPNiAPk2!vm@qQ;`Lxd|)!Io?7p>*(y("
        b"sO(SKLCbvX8*^TIy<d#QY2#!W5kfM)hKu`$}w9ygOXNa`Hz?4s!5JkCLH)cc$h!XU(*-W6yk~~rtMbg#f9uVV3"
        b"7lS(d6sicr(HR<`8eQJ;^iiO;9%@2VP&wg|nRc5KmqQ@x`+=v9@BpUoz$8m6s5%Z*HFw?9R5;U>t;j}fSX7Zon"
        b"P-!?x^Nu``$TLMH{g1?<thW0W|ogQVY<%IEfH|}3silea&tz2;fktrV5_R%BR1T4Ovkd{SRl+ZlJ_Ok7Hs%u42"
        b"!a7+x!~Hd<2#eu2Cw@=1GDs@KhaD!m{@)Q<AP*MZ)LHm?aM^`G`d#$g>;<7JhlT(#Rqar@7D43r61!G!k&a!`("
        b"T|4$#JPvwuWHigZ3JmmC+qTu_%w9Oew9y#E7UTRe3"
    ),
    5: (
        b"c-p;}{dU?g48^5aqR>I$FB0O!@HAadN&WP@l5EFG17)mdr<AxRL-+pl;f#n66@CxQbYQw%<aO9%OMlKB0-Xbv-"
        b"pi87W8v{0mlQ(Bx+dSTZV!WFa&1dn+H9D)BEmoMD<&e>usg1Zn&S%*LQ=(uhi_-^_~K=couh{2Qpp{M16~ytxD"
        b"onP#N`rHvOm+FEohVrsUDvN5i6qQ?m(ZPQF|cYW4rH$B$_+wt`gi6;$qV|*RrhfqU|drtk=x-kwvZg5E~BnnIW"
        b"|UKXUm7<yiuLfr+=z8BF=i3(jYNRuO0QV=&22abj)i<r0DNa2qKu{{<?ISZM~<XRzTLto047hsUwrfx29u0+gO"
        b"c%0C2^_jlWVj?_MyVx<!7sQ@cCQ(e<?)mq8A$Jk!ZH_47;NozKiglyUjpve>n6T<!u;pT^nHnI(x{qTjV@A4D~"
        b"%2j0xRi=-RkCH1HSNA;Cs**tf0%5sgt=U787lI*PpjomESH4~sW@<^2>SJa}|4egaNqwJb_PwmSGRyb_x>_YlZ"
        b"Hq5$ThuCT3#xoNanqn2W?WZ~bA?>(iy)fM=P6Yi@YY|V>QmGO{h&9g9e1Vb;6|F)>tE0$0KCf+=S4YAwGd1>_x"
        b"XtGc^K80I+rMRPAMA0U-Y_;3|+|&G9+-lNU&KXc!)y>iy1xHW;-r5=YGiKkZQ3l$dsD<iyCwfFx!i;l9;AA^71"
        b"9Gu^WaV_QFW(CM%}*_xI;$p>aXVE2(}Y6?+2eI^8fz$X~$;6_q&Qt#x{N{|QdTnKF`sKA9dv($l9}M?(&|&W#i"
        b"S)u~Zhn>E`5&Wu=tPJM#c`E1pHi<eA_OiafHBo)+_m|<v4s5O}ySS4<nUF(YpH<62P+$VfsNBgQOie3+3!syND"
        b"K+XycT05t+OsV0RC=am~L&}8BA=<b#A@!KRl2j$HYG*p^>A%zG6N%1JJR~s`iYuWwgCdb%7m#Q)x#<ZU83y;L8"
        b"jhKQnqp3MTGy>q5LCwQPZ(ZG3{K{|NNC&*5L9Iia~M+40;5BhClHg`z_&ML>^X>t;U0wCQi5PNM<B%+Gop`Pwr"
        b"fq@st75GQ!)5T_f5@{K4yA*d%NLZ!c(<10lS@+T~d%cR;}Oi|7(NqY>sk5q79Y^G)6!_o->eogo2SlZ<U|jTLM"
        b"HA7WP1BGNcS}iM3cf#~JPzTTsZxVk3Z76$9_|Fw*LG=(TS=zlvw^#oGHzo?~2&<g2fqtArhoH0HQOo*e4~hr<|"
        b"(V~OQ7kr7xY-&ujunW|6?tJQ*c)P3?^W$*4*zEe=~&MJoK_wPIQ%{--)+vN660qisT2w=Mv0B))QS+IH2$O{`S"
        b"DqkPs2y&W~2LM>DqJ8UicU&;faxfJB%h=)`mo)X~?veN=yWeQ$Ysq{JyJ$Sx-Y?kRS>P?}|D7!`yoqHkX?56Wv"
        b"?4tIs*f<drk6#xxyO&Vi)IPm7lyYAqO&6;+VvB=a{NZa=xef4mn=^+eY|g2%DorYJH*bOt*S{LHpx6k8CuY+U8"
        b"ZNQA&}_FFAS1dOtG!8xo})&SteT%8vF6wJS~_`0mZODe!#Ls)`R~KCWf~M"
    ),
}


def verify_paths12(covered, debug=False):
    """Check the twelfth layer of rooted blocker trees."""
    from functools import cache
    from math import isqrt
    from fractions import Fraction
    from collections import defaultdict
    from itertools import chain

    S = 1 << 22
    P = 4096

    @cache
    def trees(n):
        out = []

        def rec(v, lo, m):
            if m == 0:
                out.append(v)
                return
            for j in range(lo, m + 1):
                for t in trees(j):
                    if v and j == lo and t < v[-1]:
                        continue
                    rec(v + (t,), j, m - j)

        rec((), 1, n - 1)
        return tuple(sorted(out))

    def parents(T):
        p = [-1]

        def rec(t, i):
            for v in t:
                k = len(p)
                p.append(i)
                rec(v, k)

        rec(T, 0)
        return p

    def lab(p, j):
        dep = [0]
        for u in p[1:]:
            dep.append(dep[u] + 1)
        s = {0}
        while j:
            s.add(j)
            j = p[j]

        def tag(i):
            j = i
            while j not in s:
                j = p[j]
            return dep[j], dep[i] - dep[j]

        return tuple(sorted(map(tag, range(len(p)))))

    @cache
    def point(i):
        a = i if i <= P else 2 * P - i
        return ((P * P - a * a) * (1 if i <= P else -1), 2 * P * a, P * P + a * a)

    def low(L, z, x):
        (a, b, c), (d, e, f) = L
        if z * b >= x * a and z * e <= x * d:
            return -isqrt(z * z + x * x) - 1
        return min((z * a + x * b) // c, (z * d + x * e) // f)

    def high(L, z, x):
        return -low(L, -z, -x)

    def cheb(k, q):
        d = [Fraction(0), Fraction(1)]
        for j in range(1, k + 1):
            d.append(2 * q * d[-1] - d[-2])
        if not min(d[1 : k + 1]) > 0:
            raise ArithmeticError("bad angle")
        return d

    @cache
    def line(k, j):
        q = Fraction(j, 512)
        if not 0 < q <= 1:
            raise ArithmeticError("bad cosine")
        d = cheb(k, q)
        b = q ** (k - 1) / d[k]
        a = q**k - (d[k + 1] - q * d[k]) * b
        return int(a * S) + 2, int(b * S)

    @cache
    def first_q(k, m):
        # For q=j/m, use only values with a positive Chebyshev sequence up to k.
        for j in range(1, m + 1):
            a, b = 0, 1
            for _ in range(2, k + 1):
                a, b = b, 2 * j * b - m * m * a
                if b <= 0:
                    break
            else:
                return j
        raise ArithmeticError("empty angle range")

    @cache
    def normal(k, s):
        # Binary search near cos(arccos(s/4096)/k). Every returned line
        # is independently validated by the strict positivity check in cheb.
        low = first_q(k, 512)
        high = 512
        while low < high:
            m = (low + high) // 2
            a, b = 1, m
            for _ in range(2, k + 1):
                a, b = b, 2 * m * b - 512**2 * a
            if 4096 * b < s * 512**k:
                low = m + 1
            else:
                high = m
        return line(k, low)

    def upper(k, t, u):
        if k == 1:
            return max(0, u)
        if t <= 0:
            return 0
        u = min(t, max(-t, u))
        A, B = normal(k, (u * 4096 + t // 2) // t)
        return max(0, (A * t + B * u) // S + 1)

    @cache
    def green(k, j):
        q = Fraction(j, 256)
        d = cheb(k, q)

        def floor(x):
            return (x * S).__floor__()

        E = (floor(d[k - 1]), floor(2 / q**k), floor(-d[k + 1] / q ** (2 * k)))
        balls = []
        for i in range(1, k):
            balls.append(
                (
                    floor(q**i * d[k - i] / d[k]),
                    floor(q ** (i - k) * d[i] / d[k]),
                    1 + floor(q ** (2 * i) * d[i] * d[k - i] / d[k] ** 2),
                )
            )
        return E, balls

    @cache
    def nodes(k):
        return tuple(range(first_q(k, 256) + 1, 257, 5)) + (256,)

    def upper_quad(a, b, c, l, h):
        val = max(b * l * S + c * l * l, b * h * S + c * h * h)
        if c < 0 and 2 * c * l + b * S >= 0 >= 2 * c * h + b * S:
            val = b * b * S * S // (-4 * c)
        return a + val // (S * S) + 7

    class Bounds:
        def __init__(self, k, box, level):
            l, h, r, t = box
            self.k = k
            self.box = box
            self.ang = [point(l), point(h)]
            self.valid = True
            self.memo = {}
            self.rop = {}
            self.lens = [[] for _ in range(k + 1)]
            co = high(self.ang, S, 0)
            if upper(k, S, co) < r:
                self.valid = False
                return
            self.xhi = co * (t if co >= 0 else r) // S + 1
            self.rmax = [S] * (k + 1)
            self.rmax[k] = t
            for j in nodes(k):
                (a, b, c), balls = green(k, j)
                val = upper_quad(a, b * co // S + 1, c, r, t)
                if val < 0:
                    self.valid = False
                    return
                for i, (A, B, C) in enumerate(balls, 1):
                    R = isqrt(C * val) + 4
                    M = (
                        isqrt(
                            A * A
                            + 2 * A * B * self.xhi // S
                            + (B * t // S + 1) ** 2
                            + 2
                        )
                        + 1
                        + R
                    )
                    self.rmax[i] = min(self.rmax[i], M)
                    self.lens[i].append((A, B, R))
            if level < 3:
                for i in range(1, k):
                    self.lens[i] = (
                        sorted(self.lens[i], key=lambda v: v[2])[:4] + self.lens[i][-1:]
                    )

        def chain(self, z, x):
            rr = isqrt((z * z + x * x) * S * S) + 1
            hi = [S * z]
            lo = [S * z]
            k = self.k
            u = high(self.ang, z * S, x * S)
            v = low(self.ang, z * S, x * S)
            r, t = self.box[-2:]
            b = u * (t if u > 0 else r) // S + 1
            a = v * (r if v > 0 else t) // S
            for j in range(1, k):
                cap = upper(j + 1, rr, z * S)
                h = max(A * z + (B * a - R * rr) // S for A, B, R in self.lens[j])
                q = min(A * z + (B * b + R * rr) // S + 1 for A, B, R in self.lens[j])
                hi.append(min(q, cap))
                lo.append(h)
            hi.append(b)
            lo.append(a)
            return lo, hi, rr

        def vect(self, z, x):
            if (z, x) not in self.memo:
                self.memo[z, x] = self.chain(z, x)
            return self.memo[z, x]

        def values(self, z, x, labels):
            lo, hi, rr = self.vect(z, x)
            cache = self.rop.setdefault((z, x), {})

            def bound(i, j):
                if j == 0:
                    return hi[i]
                if (i, j) not in cache:
                    v = upper(j + i + 1, rr, hi[0])
                    if i:
                        v = min(v, upper(j + 1, rr * self.rmax[i] // S + 1, hi[i]))
                    cache[i, j] = v
                return cache[i, j]

            return {c: bound(*c) for c in labels}

        def lower(self, z, x):
            lo, hi, _ = self.vect(z, x)
            return lo + [-h // 3 for h in hi]

    def captest(B, groups, rays):
        labels = set(a for g in groups for a in g)
        for z, x in rays:
            m = max(B.lower(-z, -x))
            h = B.values(z, x, labels)

            def keep(g):
                a, b, c = sorted((h[i] for i in g))[-3:]
                return (a + 2 * b + 2 * c) * 3 >= 5 * m

            groups = [g for g in groups if keep(g)]
            if not groups:
                break
        return groups

    def value(u, v, a, b):
        C = u * b
        D = v * a
        return (C * C + C * D + D * D) * S**6 // ((a * b) ** 3)

    @cache
    def shorten(g):
        return tuple(
            sorted(
                a
                for a in set(g)
                if not any(
                    b != a and b[0] <= a[0] and sum(b) >= sum(a) and b[1] > 0 for b in g
                )
            )
        )

    @cache
    def rays(n, tilt):
        return tuple(
            (16 * (n - abs(i)) - tilt * i, 16 * i, 16 * (n - abs(i)))
            for i in range(-n, n + 1)
        )

    def test(B, groups, n, tilt):
        C = rays(n, tilt)
        last = None
        p = 0
        for z, x, u in C:
            lo = B.lower(z, x)
            if last is not None:
                v = min(
                    (
                        value(u, v, a, b) + 1
                        for a, b in zip(lo, last)
                        if a > 0 and b > 0
                    ),
                    default=None,
                )
                if v is None:
                    return groups
                p += v
            last = lo
            v = u
        gs = defaultdict(list)
        for g in groups:
            gs[shorten(g)].append(g)
        labels = set(a for g in gs for a in g)
        H = [B.values(-z, -x, labels) for z, x, _ in C]
        rem = []
        for sub, G in gs.items():
            m = [max(1, max(h[a] for a in sub)) for h in H]
            v = sum(value(r[2], s[2], a, b) for r, s, a, b in zip(C, C[1:], m, m[1:]))
            if v <= 8 * p:
                rem.extend(G)
        return rem

    # Initial centered bins
    main = [
        (-1, 0),
        (-4, -1),
        (-2, -1),
        (-1, -1),
        (-1, -2),
        (-1, -4),
        (0, -1),
        (1, -4),
        (1, -2),
        (1, -1),
        (-8, 1),
        (-4, 1),
        (-2, 1),
    ]
    more = [(-8, x) for x in range(-19, 21, 2)] + [(x, -8) for x in range(-6, 9, 2)]

    def initial(T):
        p = parents(T)
        d = [0]
        for a in p[1:]:
            d.append(d[a] + 1)
        e = sorted(upper(x + 1, S, -S) for x in d[1:])[::-1]
        return 6 * (e[0] + e[1]) + 3 * e[2] >= 5 * S

    @cache
    def gap(a, b, c, d):
        if a > d:
            a, b, c, d = c, d, a, b
        if b >= c:
            return S
        x, y, z = point(b)
        u, v, w = point(c)
        return (S * (x * u + y * v)) // (z * w) + 1

    @cache
    def reaches(r, box):
        a, b, c, d = box
        return 3 * upper(r + 1, d, d * gap(a, b, 2 * P, 2 * P) // S + 1) >= S

    start = (0, 2 * P, S // 3, S)

    def children(box):
        a, b, c, d = box
        if (b - a) * S > P * (d - c) * 3 // 2:
            m = (a + b) // 2
            return ((a, m, c, d), (m, b, c, d))
        m = (c + d) // 2
        return ((a, b, c, m), (a, b, m, d))

    class Crossing(Bounds):
        def __init__(self, k, b, cuts):
            l, h, r, t = b
            c = low((point(l), point(h)), S, 0)
            self.valid = False
            if c * (r if c > 0 else t) > cuts[k] * S:
                return
            if c > 0:
                t = min(t, cuts[k] * S // c + 1)
            t = min(t, upper(k, S, high((point(l), point(h)), S, 0)))
            if t < r:
                return
            super().__init__(k, (l, h, r, t), 1)
            if not self.valid:
                return
            self.slow = max(0, low(self.ang, 0, S))
            self.shigh = high(self.ang, 0, S)
            self.r = r
            self.I = [
                (i, k - i, self.rmax[i], cuts[i], isqrt(S * S - cuts[i] ** 2) + 1)
                for i in range(1, k)
            ]
            for z, x in [(1, 0), (0, 1)]:
                lo, hi, _ = self.vect(z, x)
                if any(a > b for a, b in zip(lo, hi)):
                    self.valid = False
                    return

        def chain(self, z, x):
            lo, hi, rr = super().chain(z, x)
            g = low(self.ang, -abs(x) * S, (z if x >= 0 else -z) * S)
            for i, h, m, u, t in self.I:
                y = min(t, m) * abs(x)
                lo[i] = max(lo[i], min(z * u, z * m) - y)
                hi[i] = min(hi[i], max(z * u, z * m) + y)
                N = min(g * u, g * m) + (h * self.r - (h - 1) * m) * abs(x) * S
                if N > 0 or self.slow or (N == 0 and x == 0):
                    w = N // (self.shigh if N >= 0 else self.slow)
                    if x >= 0:
                        lo[i] = max(lo[i], w)
                    else:
                        hi[i] = min(hi[i], -w)
            return lo, hi, rr

    @cache
    def arcs(i, c):
        ans = []
        for a in range(0, P, P // 80):
            b = min(P, a + P // 80)
            L = (point(a), point(b))
            z = high(L, S, 0)
            m = min(S, upper(i, S, z))
            if m * z < c * S:
                continue
            ans.append((m, L))
        return ans

    @cache
    def off(i, j, c, z, x):
        norm = isqrt((z * z + x * x) * S * S) + 1
        return max(
            (
                upper(j + 1, norm, high(L, z * S, abs(x) * S)) * m // S + 1
                for m, L in arcs(i, c)
            ),
            default=0,
        )

    class Grouped(Crossing):
        def __init__(self, k, b, cut):
            self.cut = cut
            super().__init__(k, b, cut)

        def values(self, z, x, labels):
            h = super().values(z, x, labels)
            for i, j in labels:
                if 0 < i < self.k and j > 0:
                    h[i, j] = min(h[i, j], off(i, j, self.cut[i], z, x))
            return h

    def tailcap(B, groups):
        k = B.k
        r, t = B.box[2:]
        c = low(B.ang, S, 0)
        L = max(S, c * S // t)
        hi = {}
        for i, j in set(chain.from_iterable(groups)):
            if i == k:
                v = upper(j + 1, S, -S)
            else:
                h = k - i
                m = B.rmax[i]
                u = (h - 1) * m - h * r if i else -c
                v = min(upper(j + 1, m, u), upper(i + j + 1, S, -c))
                v = v * S // r + 1
            hi[i, j] = v

        def keep(g):
            a, b, c = sorted(hi[p] for p in g)[-3:]
            return 3 * (a + 2 * b + 2 * c) >= 5 * L

        return [g for g in groups if keep(g)]

    TEMPLATES = {
        2: [
            [110, 500, 0, 500],
            [162, 500, 0, 500],
            [92, 500, 0, 500],
            [204, 500, 0, 500],
            [132, 500, 0, 500],
            [61, 500, 0, 500],
            [143, 500, 0, 500],
            [237, 500, 0, 500],
            [100, 500, 0, 500],
            [177, 500, 0, 500],
            [120, 500, 0, 500],
            [58, 500, 0, 500],
            [151, 500, 0, 500],
            [116, 500, 0, 500],
            [189, 500, 0, 500],
            [125, 500, 0, 500],
            [218, 500, 0, 500],
            [251, 500, 0, 500],
            [97, 500, 0, 500],
            [108, 500, 0, 500],
            [137, 500, 0, 500],
            [171, 500, 0, 500],
            [155, 500, 0, 500],
            [129, 500, 0, 500],
            [101, 500, 0, 500],
            [194, 500, 0, 500],
        ],
        3: [
            [111, 373, 500, 0, 0, 500, 0],
            [74, 261, 500, 0, 0, 238, 262],
            [84, 238, 500, 0, 73, 500, 0],
            [157, 399, 500, 0, 0, 500, 0],
            [53, 176, 500, 0, 0, 125, 375],
            [66, 229, 500, 0, 59, 500, 0],
            [88, 319, 500, 0, 0, 353, 147],
            [109, 238, 500, 0, 73, 500, 0],
            [143, 194, 500, 0, 0, 0, 500],
            [120, 311, 500, 0, 41, 500, 0],
            [84, 303, 500, 0, 29, 500, 0],
            [130, 423, 500, 0, 0, 500, 0],
            [69, 240, 500, 0, 0, 200, 300],
            [57, 76, 500, 0, 0, 0, 500],
            [185, 399, 500, 0, 0, 500, 0],
            [95, 311, 500, 0, 41, 500, 0],
            [68, 236, 500, 0, 71, 500, 0],
            [92, 332, 500, 0, 0, 442, 58],
            [109, 403, 500, 0, 0, 500, 0],
            [80, 287, 500, 0, 0, 253, 247],
            [60, 205, 500, 0, 0, 158, 342],
            [176, 257, 500, 0, 0, 0, 500],
            [139, 311, 500, 0, 41, 500, 0],
            [90, 131, 500, 0, 0, 0, 500],
            [104, 382, 500, 0, 0, 500, 0],
            [142, 373, 500, 0, 0, 500, 0],
        ],
        4: [
            [161, 213, 443, 500, 0, 0, 0, 0, 500, 0],
            [123, 296, 423, 500, 0, 0, 0, 359, 141, 0],
            [93, 124, 307, 500, 0, 0, 83, 0, 500, 0],
            [132, 346, 420, 500, 0, 0, 0, 500, 0, 0],
            [113, 138, 359, 500, 0, 0, 0, 0, 324, 176],
            [105, 182, 382, 500, 0, 0, 59, 97, 403, 0],
            [131, 171, 436, 500, 0, 0, 0, 0, 500, 0],
            [95, 238, 307, 500, 0, 0, 62, 485, 15, 0],
            [84, 102, 261, 500, 0, 0, 0, 0, 194, 306],
            [119, 253, 436, 500, 0, 0, 0, 220, 280, 0],
            [154, 389, 446, 500, 0, 0, 0, 500, 0, 0],
            [112, 149, 373, 500, 0, 0, 42, 0, 500, 0],
            [117, 269, 314, 500, 0, 0, 79, 500, 0, 0],
            [124, 222, 461, 500, 0, 0, 0, 116, 384, 0],
            [88, 188, 309, 500, 0, 0, 81, 248, 252, 0],
            [65, 76, 192, 500, 0, 0, 0, 0, 129, 371],
            [121, 153, 396, 500, 0, 0, 0, 0, 408, 92],
            [94, 129, 314, 500, 0, 0, 97, 0, 500, 0],
            [97, 122, 310, 500, 0, 0, 0, 0, 257, 243],
            [119, 304, 385, 500, 0, 0, 15, 500, 0, 0],
            [138, 187, 469, 500, 0, 0, 0, 0, 500, 0],
            [126, 283, 453, 500, 0, 0, 0, 258, 242, 0],
            [104, 118, 135, 500, 0, 0, 0, 0, 0, 500],
            [87, 152, 313, 500, 0, 0, 95, 102, 398, 0],
            [112, 156, 382, 500, 0, 0, 60, 0, 500, 0],
            [130, 326, 437, 500, 0, 0, 0, 389, 111, 0],
        ],
        5: [
            [196, 240, 424, 466, 500, 0, 0, 0, 0, 0, 500, 0, 0],
            [150, 179, 214, 414, 500, 0, 0, 0, 68, 0, 0, 500, 0],
            [181, 210, 243, 483, 500, 0, 0, 0, 0, 0, 0, 500, 0],
            [128, 154, 295, 333, 500, 0, 0, 0, 91, 0, 500, 0, 0],
            [163, 191, 351, 457, 500, 0, 0, 0, 0, 0, 348, 152, 0],
            [135, 257, 366, 412, 500, 0, 0, 0, 42, 291, 209, 0, 0],
            [110, 130, 207, 333, 500, 0, 0, 0, 106, 0, 174, 326, 0],
            [151, 178, 276, 472, 500, 0, 0, 0, 0, 0, 150, 350, 0],
            [148, 322, 393, 448, 500, 0, 0, 0, 0, 436, 64, 0, 0],
            [141, 205, 359, 403, 500, 0, 0, 0, 51, 106, 394, 0, 0],
            [127, 152, 188, 399, 500, 0, 0, 0, 74, 0, 14, 486, 0],
            [127, 142, 168, 376, 500, 0, 0, 0, 0, 0, 15, 304, 181],
            [174, 205, 401, 453, 500, 0, 0, 0, 0, 0, 500, 0, 0],
            [141, 155, 229, 426, 500, 0, 0, 0, 0, 0, 101, 293, 106],
            [113, 254, 291, 335, 500, 0, 0, 0, 82, 500, 0, 0, 0],
            [148, 267, 402, 454, 500, 0, 0, 0, 0, 247, 253, 0, 0],
            [154, 182, 301, 468, 500, 0, 0, 0, 0, 0, 201, 299, 0],
            [111, 206, 297, 334, 500, 0, 0, 0, 90, 281, 219, 0, 0],
            [108, 130, 157, 336, 500, 0, 0, 0, 119, 0, 2, 498, 0],
            [121, 143, 261, 332, 500, 0, 0, 0, 92, 0, 371, 129, 0],
            [98, 106, 115, 268, 500, 0, 0, 0, 0, 0, 0, 193, 307],
            [143, 172, 213, 454, 500, 0, 0, 0, 21, 0, 14, 486, 0],
            [159, 228, 406, 456, 500, 0, 0, 0, 0, 95, 405, 0, 0],
            [149, 171, 202, 452, 500, 0, 0, 0, 0, 0, 13, 434, 53],
            [127, 153, 232, 399, 500, 0, 0, 0, 69, 0, 138, 362, 0],
            [136, 165, 286, 400, 500, 0, 0, 0, 58, 0, 282, 218, 0],
        ],
        6: [
            [150, 164, 180, 294, 377, 500, 0, 0, 0, 0, 119, 0, 0, 308, 192, 0],
            [163, 179, 306, 350, 376, 500, 0, 0, 0, 0, 107, 0, 426, 74, 0, 0],
            [135, 147, 161, 176, 378, 500, 0, 0, 0, 0, 125, 0, 0, 0, 500, 0],
            [198, 220, 310, 453, 481, 500, 0, 0, 0, 0, 0, 0, 190, 310, 0, 0],
            [158, 175, 242, 358, 378, 500, 0, 0, 0, 0, 118, 0, 169, 331, 0, 0],
            [180, 198, 219, 335, 486, 500, 0, 0, 0, 0, 0, 0, 0, 218, 282, 0],
            [189, 208, 259, 401, 484, 500, 0, 0, 0, 0, 0, 0, 74, 291, 135, 0],
            [216, 244, 395, 419, 443, 500, 0, 0, 0, 0, 63, 0, 500, 0, 0, 0],
            [204, 224, 380, 445, 477, 500, 0, 0, 0, 0, 0, 0, 398, 102, 0, 0],
            [166, 183, 202, 356, 377, 500, 0, 0, 0, 0, 116, 0, 0, 500, 0, 0],
            [134, 147, 162, 210, 381, 500, 0, 0, 0, 0, 134, 0, 0, 87, 413, 0],
            [159, 174, 191, 260, 449, 500, 0, 0, 0, 0, 0, 0, 0, 103, 325, 73],
            [158, 172, 188, 206, 445, 500, 0, 0, 0, 0, 77, 0, 0, 0, 500, 0],
            [156, 203, 340, 359, 379, 500, 0, 0, 0, 0, 116, 92, 408, 0, 0, 0],
            [128, 141, 155, 190, 365, 500, 0, 0, 0, 0, 0, 0, 0, 34, 261, 205],
            [181, 255, 403, 436, 472, 500, 0, 0, 0, 0, 0, 153, 347, 0, 0, 0],
            [192, 210, 229, 380, 481, 500, 0, 0, 0, 0, 3, 0, 0, 321, 179, 0],
            [178, 199, 268, 404, 433, 500, 0, 0, 0, 0, 69, 0, 153, 347, 0, 0],
            [181, 197, 215, 365, 441, 500, 0, 0, 0, 0, 60, 0, 0, 364, 136, 0],
            [170, 186, 204, 269, 486, 500, 0, 0, 0, 0, 24, 0, 0, 91, 409, 0],
            [158, 173, 189, 254, 447, 500, 0, 0, 0, 0, 84, 0, 0, 103, 397, 0],
            [180, 204, 327, 406, 435, 500, 0, 0, 0, 0, 66, 0, 334, 166, 0, 0],
            [231, 245, 267, 488, 500, 500, 0, 0, 0, 0, 0, 0, 19, 481, 0, 0],
            [125, 132, 140, 148, 331, 500, 0, 0, 0, 0, 0, 0, 0, 0, 254, 246],
            [172, 192, 218, 357, 434, 500, 0, 0, 0, 0, 82, 0, 12, 341, 148, 0],
            [183, 195, 209, 230, 504, 500, 0, 0, 0, 0, 0, 0, 0, 11, 489, 0],
        ],
        7: [
            [207, 221, 236, 252, 371, 384, 500, 0, 0, 0, 0, 0, 134, 0, 0, 0, 500, 0, 0],
            [155, 165, 175, 186, 198, 386, 500, 0, 0, 0, 0, 0, 143, 0, 0, 0, 0, 500, 0],
            [208, 224, 240, 354, 368, 383, 500, 0, 0, 0, 0, 0, 129, 0, 0, 500, 0, 0, 0],
            [
                216,
                233,
                281,
                372,
                466,
                488,
                500,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                90,
                208,
                202,
                0,
                0,
            ],
            [257, 273, 291, 310, 429, 447, 500, 0, 0, 0, 0, 0, 78, 0, 0, 0, 500, 0, 0],
            [
                208,
                222,
                247,
                322,
                419,
                494,
                500,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                28,
                147,
                193,
                132,
                0,
            ],
            [
                212,
                244,
                323,
                428,
                463,
                487,
                500,
                0,
                0,
                0,
                0,
                0,
                0,
                45,
                179,
                240,
                36,
                0,
                0,
            ],
            [
                188,
                200,
                214,
                228,
                318,
                486,
                500,
                0,
                0,
                0,
                0,
                0,
                31,
                0,
                0,
                0,
                167,
                333,
                0,
            ],
            [
                157,
                166,
                176,
                187,
                276,
                384,
                500,
                0,
                0,
                0,
                0,
                0,
                136,
                0,
                0,
                0,
                226,
                274,
                0,
            ],
            [
                194,
                223,
                324,
                396,
                417,
                440,
                500,
                0,
                0,
                0,
                0,
                0,
                76,
                39,
                290,
                171,
                0,
                0,
                0,
            ],
            [
                176,
                189,
                203,
                219,
                312,
                450,
                500,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                167,
                246,
                87,
            ],
            [227, 239, 253, 267, 444, 492, 500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 423, 77, 0],
            [
                188,
                199,
                211,
                329,
                362,
                382,
                500,
                0,
                0,
                0,
                0,
                0,
                122,
                0,
                0,
                437,
                63,
                0,
                0,
            ],
            [
                189,
                203,
                219,
                267,
                383,
                439,
                500,
                0,
                0,
                0,
                0,
                0,
                95,
                0,
                0,
                98,
                296,
                105,
                0,
            ],
            [
                201,
                218,
                236,
                331,
                419,
                439,
                500,
                0,
                0,
                0,
                0,
                0,
                87,
                0,
                0,
                270,
                230,
                0,
                0,
            ],
            [207, 220, 233, 247, 263, 448, 500, 0, 0, 0, 0, 0, 86, 0, 0, 0, 0, 500, 0],
            [187, 198, 210, 223, 246, 502, 500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 480, 0],
            [
                201,
                218,
                269,
                380,
                416,
                439,
                500,
                0,
                0,
                0,
                0,
                0,
                78,
                0,
                126,
                326,
                48,
                0,
                0,
            ],
            [182, 193, 205, 218, 366, 382, 500, 0, 0, 0, 0, 0, 127, 0, 0, 0, 500, 0, 0],
            [230, 244, 259, 336, 478, 495, 500, 0, 0, 0, 0, 0, 0, 0, 0, 164, 336, 0, 0],
            [257, 269, 282, 465, 480, 496, 500, 0, 0, 0, 0, 0, 0, 0, 0, 500, 0, 0, 0],
            [
                183,
                194,
                206,
                219,
                328,
                448,
                500,
                0,
                0,
                0,
                0,
                0,
                84,
                0,
                0,
                0,
                238,
                262,
                0,
            ],
            [
                180,
                191,
                307,
                344,
                362,
                382,
                500,
                0,
                0,
                0,
                0,
                0,
                121,
                0,
                420,
                80,
                0,
                0,
                0,
            ],
            [224, 241, 380, 437, 460, 484, 500, 0, 0, 0, 0, 0, 5, 0, 390, 110, 0, 0, 0],
            [255, 273, 292, 408, 427, 446, 500, 0, 0, 0, 0, 0, 74, 0, 0, 500, 0, 0, 0],
            [180, 192, 204, 218, 232, 486, 500, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 500, 0],
        ],
    }
    from fractions import Fraction as Fr

    def inverse(X):
        n = len(X)
        M = [
            list(map(Fr, row)) + [Fr(i == j) for i in range(n)]
            for j, row in enumerate(X)
        ]
        for j in range(n):
            p = M[j][j]
            if p <= 0:
                raise ArithmeticError("not positive definite")
            U = [v / p for v in M[j]]
            for i in range(n):
                q = M[i][j]
                M[i] = [a - q * b for a, b in zip(M[i], U)] if i != j else U
        return [row[n:] for row in M]

    @cache
    def lengths(k, cuts):
        out = []
        g = 10**10
        for row in TEMPLATES[k]:
            a = list(map(Fr, row[:k]))
            nu = list(map(Fr, row[k : 2 * k - 1]))
            t = row[2 * k - 1 :]
            l = [Fr(v, sum(t)) for v in t]
            if min(a + nu + l) < 0:
                raise ArithmeticError("negative multiplier")
            U = inverse(
                [
                    [
                        a[i] if i == j else -a[max(i, j)] / 2 if abs(i - j) == 1 else 0
                        for j in range(k - 1)
                    ]
                    for i in range(k - 1)
                ]
            )
            A = nu.copy()
            A[0] += a[0]
            B = [Fr(0)] * (k - 1)
            B[-1] = a[-1]

            def dot(x, y):
                return sum(
                    u * v * U[i][j] for i, u in enumerate(x) for j, v in enumerate(y)
                )

            V = dot(l, l)
            α = dot(A, l) / 2
            β = dot(B, l) / 2
            C = V * (dot(A, A) / 4 - sum(v * p for v, p in zip(nu, cuts[1:k])) / S)
            D = V * dot(A, B) / 2
            E = V * (dot(B, B) / 4 - a[-1])
            out.append(tuple(v * g // 1 for v in (α, β, C, D, E)))
        return tuple(out)

    class Extended(Grouped):
        def __init__(self, k, b, cuts):
            super().__init__(k, b, cuts)
            if not self.valid:
                return
            self.ext = []
            if not selected or k not in TEMPLATES:
                return
            r, t = self.box[2:]
            cen = (r + t) // 2
            a, c, f = point((self.box[0] + self.box[1]) // 2)
            x = cen * a // f
            g = 10**10
            for index, (A, B, C, D, E) in enumerate(lengths(k, tuple(cuts))):
                if not ((selected >> index) & 1):
                    continue
                N = C + (D * x) // S + E * cen * cen // S**2
                rho = isqrt(max(g * g // 1000000, N * g))
                # Affine upper bound on the radius by AM-GM.
                d = D * g // (2 * rho)
                e = E * g // (2 * rho)
                h = ((C + 4) * g + rho * rho) // (2 * rho) + 8
                self.ext.append((A, B, d, e, h))

        def extra(self, z, x):
            norm = isqrt((z * z + x * x) * S * S) + 1
            g = 10**10
            r, t = self.box[2:]
            lo = []
            for A, B, d, e, h in self.ext:
                w = low(self.ang, (B * z) * S - d * norm, B * x * S)
                u = e * norm
                v = min((w * S - u * r) * r, (w * S - u * t) * t)
                if u < 0 and 2 * u * t <= w * S <= 2 * u * r:
                    v = w * w * S * S // (4 * u)
                lo.append((A * z * S + v // (S * S) - h * norm) // g)
            return lo

        def lower(self, z, x):
            h = super().lower(z, x)
            if self.ext:
                h.extend(self.extra(z, x))
                h.extend(v // 3 for v in self.extra(-z, -x))
            return h

    def apex(u, v, a, b, d):
        A = u * b
        B = v * a
        return (A * A + A * B + B * B) * S**6 * d // ((a * b) ** 3) + 1

    def above(H, G, u, v):
        # Upper convex envelope of linear endpoint lower bounds.
        a = max(H)
        d = max(G)
        if a <= 0 or d <= 0:
            return None
        i = H.index(a)
        j = G.index(d)
        if G[i] == d:
            return value(u, v, a, d) + 1
        g = G[i]
        h = H[j]
        hull = []
        for p, q in sorted(
            ((l, r) for l, r in zip(H, G) if l >= h and r >= g), reverse=True
        ):
            if hull and q <= hull[-1][1]:
                continue
            while len(hull) >= 2:
                (x, y), (z, t) = hull[-2:]
                if (x - z) * (q - t) < (z - p) * (t - y):
                    break
                hull.pop()
            hull.append((p, q))
        l, r = 1, 0
        u0 = u
        z0 = a
        s = 0
        for (a, b), (c, e) in zip(hull, hull[1:]):
            L = e - b
            R = a - c
            z = a * e - b * c
            U = u * L + v * R
            if z <= 0:
                return None
            s += apex(u0, U, z0, z, l * R - r * L)
            l, r, u0, z0 = L, R, U, z
        return s + apex(u0, v, z0, d, l)

    def pair(n, H, E, P, C, target):
        L = len(H)
        ds = [0] * L
        v = 0
        for j in range(L - 1):
            a = H[j]
            b = H[j + 1]
            A = C[j][2] * b
            B = C[j + 1][2] * a
            den = (a * b) ** 3
            v += (A * A + A * B + B * B) * S**6 // den
            ds[j] += (3 * A * A + 2 * A * B + B * B) * S**7 // (a * den)
            ds[j + 1] += (A * A + 2 * A * B + 3 * B * B) * S**7 // (b * den)
        if v > target:
            return v, v
        t = [n - abs(j - n) for j in range(L)]
        X, Y = P
        U = [0]
        V = [0]
        best = 0
        # Trim ends with no possible gain over the baseline.
        candidates = []
        x = y = T = 0
        for j in range(L):
            du, dv = U[-1], V[-1]
            useX = X[j] > E[j] and ds[j] > 0
            useY = Y[j] > E[j] and ds[j] > 0
            if useX or useY:
                candidates.append((j, x, y, T, useX, useY))
            x += ds[j] * t[j]
            y += ds[j] * (j - n)
            T += ds[j] * E[j]
            if useX or useY:
                i = max(0, j - 1)
                for l, x0, y0, T0, firstX, firstY in reversed(candidates):
                    if not (useX and firstX or useY and firstY):
                        continue
                    f = x - x0
                    g = y - y0
                    while i > 0 and t[i] * g < (i - n) * f:
                        i -= 1
                    a = f * (i + 1 - n) - t[i + 1] * g
                    b = t[i] * g - (i - n) * f
                    if a < 0 or b < 0:
                        raise ArithmeticError("ray ordering")
                    if useX and firstX:
                        gx = (a * X[i] + b * X[i + 1] + n - 1) // n - (T - T0)
                        du = max(du, gx)
                        best = max(best, gx + V[l])
                    if useY and firstY:
                        gy = (a * Y[i] + b * Y[i + 1] + n - 1) // n - (T - T0)
                        dv = max(dv, gy)
                        best = max(best, gy + U[l])
            U.append(du)
            V.append(dv)
        return v, v + max(0, sum(s * (h - e) for s, h, e in zip(ds, H, E)) - best) // S

    class Sharp(Extended):
        def __init__(self, k, b, cuts, I=None, angles=None):
            super().__init__(k, b, cuts)
            if not self.valid:
                return
            self.extraoff = {}
            self.prefix = {}
            for i in range(1, k) if I is None else I:
                bins = []
                h = k - i
                rr = self.r
                lo, hi, _ = self.vect(1, 0)
                xl, xu, _ = self.vect(0, 1)
                c = high(self.ang, S, 0)
                step = S // (
                    128
                    if k == 5 and angles is not None and angles[2] == S * 50 // 100
                    else 32
                )
                for t in range(S, max(0, rr - step), -step):
                    v = t - step
                    if v > self.rmax[i] or t < rr:
                        continue
                    t = min(t, self.rmax[i])
                    z = max(lo[i], v * (i * v - (i - 1) * S) // S)
                    if angles is not None and i >= 2:
                        z = max(z, v * angles[i] // S)
                    Z = min(hi[i], t)
                    if z > Z:
                        continue
                    X = max(xl[i], -isqrt(t * t - z * z) - 1)
                    # lower cos from tangent family
                    u = h * rr - (h - 1) * t
                    if h > 2:
                        for s in (-3800, -2180, -440, 950, 2450):
                            A, D = normal(h, s)
                            u = max(u, (rr * S - A * t) // D)
                    Y = u * S - max(z * c, Z * c)
                    if self.slow or Y > 0:
                        X = max(X, Y // (self.shigh if Y >= 0 else self.slow))
                    H = min(xu[i], isqrt(t * t - z * z) + 1)
                    if X <= H:
                        bins.append((t, z, Z, X, H))
                if not bins:
                    self.valid = False
                    return
                self.prefix[i] = bins

        def values(self, z, x, labels):
            raw = super().values(z, x, labels)
            for i, j in labels:
                if j > 0 and i in self.prefix:
                    key = (z, x, i, j)
                    if key not in self.extraoff:
                        rr = self.vect(z, x)[-1]
                        self.extraoff[key] = max(
                            upper(
                                j + 1,
                                R * rr // S + 1,
                                z * (Z if z >= 0 else l) + x * (H if x >= 0 else L),
                            )
                            for R, l, Z, L, H in self.prefix[i]
                        )
                    raw[i, j] = min(self.extraoff[key], raw[i, j])
            return raw

    def set_angles(cuts, b, k):
        c = low((point(b[0]), point(b[1])), S, 0)
        if c > cuts[k]:
            return None
        return cuts[:2] + tuple(v * (8 * b[2] // S) // 8 for v in cuts[2:k]) + (S,)

    def set_B(k, b, cuts, cls, groups):
        slices = set_angles(cuts, b, k)
        if slices is None:
            return None
        if cls == 1:
            return Grouped(k, b, slices)
        J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
        return Sharp(k, b, slices, J, cuts)

    @cache
    def choices(g):
        k = max(i for i, j in g)
        Q = max(g, key=lambda v: (sum(v), v[1]))
        R = max(
            (v for v in g if v[0] < k and v[1] > 0 and v != Q),
            key=lambda v: (v[1], sum(v)),
            default=None,
        )
        if R is None:
            return keys(g)
        L = list(g)
        L.remove(Q)
        L.remove(R)
        return (Q, R), shorten(tuple(L))

    @cache
    def keys(g):
        a = list(g)
        Q = []
        for j in range(2):
            h = max(a, key=lambda v: (sum(v), v[1]))
            Q.append(h)
            a.remove(h)
        return tuple(Q), shorten(tuple(a))

    def plus(B, n, t):
        C = rays(n, t)
        last = None
        p = 0
        for z, x, u in C:
            lo = B.lower(z, x)
            if last is not None:
                best = above(last, lo, v, u)
                if best is None:
                    return 0
                p += best
            last = lo
            v = u
        return p

    def pair_bound(B, g, n, t, p, select):
        C = rays(n, t)
        H = []
        X = []
        Y = []
        E = []
        (q, r), bg = select(g)
        for z, x, u in C:
            h = B.values(-z, -x, bg + (q, r))
            e = max(1, max(h[a] for a in bg))
            E.append(e)
            X.append(h[q])
            Y.append(h[r])
            H.append(max(e, h[q], h[r]))
        V, U = pair(n, H, E, (X, Y), C, 8 * p)
        if V <= 0:
            return False
        W = min(U - V, V * 3 // 5)
        val = V * (4 * V) ** 4 // (4 * V - W) ** 4
        return val > 8 * p

    def grouped(B, gs, n, t, select=keys):
        p = plus(B, n, t)
        if p <= 0:
            return gs
        out = []
        tested = {}
        for g in gs:
            q = select(g)
            if q not in tested:
                tested[q] = pair_bound(B, g, n, t, p, select)
            if not tested[q]:
                out.append(g)
        return out

    def stage_tests(m, k, d):
        t = {
            11: {2: 6, 3: 8, 4: 11, 5: 12, 6: 9, 7: 7},
            10: {2: 6, 3: 7, 4: 7, 5: 5, 6: 4},
        }.get(m, {}).get(k, 5 if k == 2 else 6)
        n = (
            12
            if d <= 12
            else 15
            if d <= 14
            else 20
            if d <= 15
            else 23
            if d <= 16
            else 26
            if d <= 17
            else 34
            if d <= 19
            else 42
        )
        return [
            (n, t),
            (n, t + 1 if d >= 18 else t - 2),
            (n, t + 2),
            (n, t + 4),
            (n, t - 4),
        ]

    def check_code(B, groups, m, k, d, j):
        if j == 0:
            return captest(B, groups, main)
        if j == 1:
            return captest(B, groups, more)
        if j <= 7:
            n, t = [(8, 7), (10, 3), (10, 11), (14, 5), (14, 9), (14, 15)][j - 2]
            return test(B, groups, n, t)
        n, t = stage_tests(m, k, d)[j - 8]
        return grouped(B, groups, n, t)

    def make_B(k, b, cuts, cls, groups):
        if cls == 1:
            return Grouped(k, b, cuts)
        if cls == 2:
            return Extended(k, b, cuts)
        J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
        return Sharp(k, b, cuts, J)

    @cache
    def earlier(cuts, d, k):
        for i in range(2, k):
            success = False
            for c in range(cuts[i], S, S // 128):
                v = upper(i, S, min(c + S // 128, S))
                if 3 * upper(d - i + 1, v, -c * v // S + 1) >= S:
                    success = True
                    break
            if not success:
                return False
        return True

    def addon(B, groups, m, k, d, j):
        if j < 8:
            return check_code(B, groups, m, k, d, j)
        n = (
            12
            if d <= 11
            else 15
            if d <= 13
            else 18
            if d <= 14
            else 22
            if d <= 16
            else 26
        )
        t = [3, 5, 2, 4, 7][j - 8]
        return grouped(B, groups, n, t, choices)

    def collect12():
        groups = defaultdict(dict)
        if len(trees(12)) != 4766:
            raise ArithmeticError("twelfth tree count")
        arm_count = initial_count = deep_count = 0
        for idx, t in enumerate(trees(12)):
            p = parents(t)
            paths = [[]]
            for j, u in enumerate(p[1:], 1):
                paths.append(paths[u] + [j])
            h = list(map(len, paths))
            m = max(h)
            if idx in (4309, 4601):
                mode = 2
            elif idx in (1677, 3151, 1782, 3253):
                mode = 1
            elif m >= 9 or idx in (
                285,
                508,
                630,
                685,
                706,
                713,
                716,
                717,
                889,
                1097,
                1216,
                1268,
                1289,
                1296,
                1299,
                1300,
                1529,
                1576,
                1596,
                1603,
                1606,
                1607,
                1721,
                1740,
                1747,
                1750,
                1751,
                1797,
                1803,
                1806,
                1807,
                1818,
                1824,
                1827,
                1828,
                1832,
                1834,
                1835,
                1837,
                1838,
                2064,
                2186,
                2241,
                2262,
                2269,
                2272,
                2273,
                2417,
                3289,
                4705,
            ):
                mode = 0
            else:
                if not initial(t):
                    initial_count += 1
                elif covered(p):
                    arm_count += 1
                else:
                    raise ArithmeticError(("uncovered short tree", idx, p))
                continue
            deep_count += 1
            trunk = max(paths, key=len)
            for path in paths:
                d = len(path)
                if 3 * upper(d + 1, S, -S) < S:
                    continue
                if d < 4:
                    raise ArithmeticError("short mark")
                if mode == 2:
                    nums = (
                        (50, 62, 74, 87, 98, 100)
                        if path[-1] in trunk
                        else (59, 70, 100)
                    )
                elif mode == 1:
                    nums = (57, 67, 79, 90, 100)
                elif m == 11:
                    nums = (13, 4, 6, 10, 14, 15, 15, 15, 15, 15)
                elif m == 10 and h.count(m) > 1:
                    nums = (18, 9, 21, 38, 55, 70, 85, 100)
                elif m == 10:
                    nums = (20, 20, 34, 52, 68, 83, 100)
                elif m == 9:
                    nums = (29, 40, 65, 79, 100)
                else:
                    nums = (36, 55, 75, 100)
                cuts = tuple(S * u // 100 for u in (100, 10) + nums)
                if len(cuts) <= d and cuts[-1] < S:
                    raise ArithmeticError("insufficient thresholds")
                for k, v in enumerate(path, 1):
                    if 2 <= k < len(cuts) and (mode != 2 or earlier(cuts, d, k)):
                        g = lab(p, v)
                        row = groups[mode, m, k, cuts]
                        row[g] = max(d, row.get(g, 0))
        print(
            "Twelve labels, initial, arms and path checks",
            initial_count,
            arm_count,
            deep_count,
        )
        print(
            "Twelve labels, profiles and groups",
            sum(map(len, groups.values())),
            len(groups),
        )
        return groups

    import base64, zlib

    raw = zlib.decompress(
        base64.b85decode(
            b"c-rl~VQ(Erk|0=BuO3+>wLP!=%xk)3EZ!qUnX<QU#gl}SJ`BL8=Ub3^z`<$_FqZjYNQ@dV&%mJ@=!To0nwHhJ7SM+_"
            b"t`DbM_ygfq_X-CO&>yBT^Whr1`xo}(%mDKn77L7VfE&Kb%&N-BjEsDdRqxS~S_B+=j*5(ojEszojLgc4BKKb$`Tn{R"
            b"ZUW3TFNakLhX}t7AXRS+X#7&azZ*!}ZA6m;$+rm%^@k<jCQ3ohLjb9#>Te_Z=9_Oi3PyoEF{XpK<)D^MDxkus-wNUy"
            b"v4pT}jwJW<#7`BbFMsy|9+t&45x_wDe(Kg<m-x-^*)D*q-ci7}6Mrde4;w_EQdZ>eBg)?RGUSM|kLryGnjvF!bF5{X"
            b";2$GC5#$DFVk8OQ=ipXAX(>L~+9P7r_$|D{;6U*)ct*abQ>4OWqv_Ii2rmcubK2NXn@HY_b58U!wkT}*l+|%&;XW!G"
            b"A-kn4ng6#<{KnoXN5B2E74`-Y17*fuI<$2h$}WNtify1ge~!F;PEc+lpMdA(yu}=`idsSGHX>%LF41d{&nnS(d^q&-"
            b"_eU}qk1<1{ER0VguMC^sR#Upl8JNi1*Ayl+a>!AHHuT19aK0Y0qrs7P7WRAEoREj|s5sKVl(!qngDIP}h_hDe5>dgB"
            b"7#Gy)V4JY6m=QhV@z@7(5%%zyhAI_%^$>gGH^`??#OfU)ev2FVdCsg95iRvUrD9-yJeIS^VBUHRwkhkU@niU-((kJ&"
            b"%k)dzY#kb^2Y)SRuSx8&IsE<j97V9ys%p%LZ(-TnY)Njn*5QcJ7j59}Mw}^a@OzCv>&;_Tg>AquXY7rmLff8m>TR(u"
            b"qvAS$4uL-(;rTHq_+wqQU;V8z))8$mxi>=Q#JzY;;jb$q=8K%M>f!rgKP8m`bL1kT>Gnxc#@>i4bln|lInZYCZ)%m@"
            b"Mg6#n@T+KbMrCnVy?I^8f0d}cORRP`8JJLQ`$yk4Ayvd!lddxAz1Dg~&w*4Pwd-9k#NG%W=2bRPuI3ui<9-Pv#Ah32"
            b"Y_=Jr#=im@GDcR+SOZ3Ef6LiNgD_{zO|ykjBbulMWt(>0Zq$mAH-6wqJ7SCuzCPP~_{cl5R$F*QzxC$q$cJOY{Md=F"
            b"t1hvh$np7D&#OdKwu&GpZ`t+kTCNf_p?w!IGE`VgL&CaN(LC5idjVaBPsTe4n7+&K6039ba+Ejbw2QK<oX~3Q^+nBg"
            b"SR(I!I=1j@f&S+jk>AGiBYw)?>ks8jWfaYPyN26FZd2o9Vy_LB#TY0L#^bWH;$Kpx8sfJ5IYWDce6|hDg{5<`-`=(n"
            b"2UvS2^;v1Bq`8opl<K#EsVJAy*u*Hf>6CMu;I;v3>{Km{&&4&jp~>w^l$Ny%n$1h+;w#1fXM*x?9>u22KmEh!HD>cS"
            b"k7ASN+TVO0D;fx^ryu^|p9;)}|LN=4mEQnu$NH%x{~IacZ*+|cBkIL6XgSZt{o>b&L0`b%pi+R(PnEP1{`B|%Bslac"
            b"eBGkoe=TVK?(5=d0;JXW8uOLJeD$@t`(VhaG$zVwjmc8qd~N7W{qCec|K{sD4<LRE_{SO}N)<9EKq^ZHSgN4h(Ud>`"
            b"O5p$ME6wej;<tbzQ}=U#7iAqi#fV|Hk?*Cv9JSBb2M~K6{1jq1+$f*6?S0z5-e%l5vqm-EHMB5UX3+Ob?;%D_<x9oy"
            b"4KPxM4n7xB8}q8Y_a`~@<@hQorB(N(-QxYq2=KWQ?ZjD)*~zlPU#+Jn<_?bJbH&*6(w6Bu!!}5Fj9G~jITWQ%%(2`7"
            b"ErK5Jis=phP>#eB*7(0eenXAWV#M`}@u)_nfbadwe@l#fogCL!ypk&pdW=^i7mnFx=hOU8h5!7#@}h?SBsHe=Q$si>"
            b"LjP9j=P!RRE$0tN!^me!uW0K08`GECzVU0z*D3gyUrFy84I(U?IfH8-TVeJs?~3``nSbSbUEbJ931$JfH}Q{ONk3or"
            b"mX%5VO3?iCSI*s;=mck#B|WVDFQq+8&3H9j>!h@5dp7y`SAPs@m#}J=Z5#8H#Qd|Y@gD*HpG&-M^*`3_Dt`aV|JTu8"
            b"H+JpFFm~Q6{6E*6`{~1-P9k_F#nXp3Hxh^ar2p_=|67UgNA4LGLVDEO7G+w|KYwM)R{r+-fwMgON1e;c8PP@V%`?R8"
            b"j4NK<^EJ?AJoUfh(Di0|@m%RYvDQJWB;J`WyHp&wGL0CkLVsO&wHOhcI~iziW@9Kk#0<S&o#YTrub2Acyi0;J6`b5f"
            b")F`_4_XvNDzwPB2YA4O?s#%W0FDG^GbR)2Jp(A4Gwfqh5Sm0PbXH2!>OxXipd!eQLJ=M%3@i}zT>AhxTZxCi$RwT?G"
            b"HlpdADH$TKU)pFft~sTm*8Kez-hS*fv$W8eD|8fdX1e+DpEqa!eE00Pf{JHm#eZYYI@zAH{0>hzBhGMlU@n?Z&%zqF"
            b"U)uk-WIu3?d4(f?%B}^>$o({o-a$#k40$vo{(Q;VF$|yb`5ncj<;+=fLx;}(>bbO?P1k>b{Eh5q!>qk$KJBDQ&uu3O"
            b"rj)yxHf5h-V@^!3N77Wa3y7bN(;gvb(#tG4#cxfS1xaYPx0Bv<YJkd9wLil^#k&3zN6@Y~JoCWXIcu3Vxdnfz4exwS"
            b"tpr0Q!SgBA?;EIIf9;rNJ8&(`(ZI%x`l8QnOF#8#i8^yK^tNlm>&^OTe&p8zZ62RX=@T<Ao-v!v&eZ(wr`#rVLP0)d"
            b"gtWnuJo0hFG17*YW}3!EQ4)93SVFgrjUtW@ch6$tw@tZ&Fpz$S<bx@FZ5-8-k7X3Wv!zj#S(IvS8WU2DP+M%wIJGLT"
            b"X+|VZy9Y;^FBTnTNCt@+uZhz{<Fzza94dN+5l=PdoPlxm_{h>Ngg)!C*E@wIaVP6!sXIQgEi;QFH>Kb+tvBQBT#bnt"
            b"^c>1j!BfGgw60{WI>%({8J8_JpPh?M`8$$l2S_`Xm@&YZJ$NoQpB5NExhCM+nx!R!+gesa%a$a5Z%s#Zdo`wLX_h4}"
            b"eReFJK>0iAQl`(&Dedh6O89#sY$KhlY0gWTxs?ayG4T_rRRIwua&effWttNHmJ&`Z$x&Sq<g8lZtjpP6i1EuXjoZY@"
            b"4bD4P*mEdFiD4d1pY@c5*dr^AUB4kl!JSNxDg9J)PD_Ya*_?Tq9~)GjP{`ww3YS`vvh7BiQel>W$J3a8TChx9bJG&?"
            b"kV~0uhfA4>uP|8_CC(X~7{Al}p*?;_S!T^XdjJFJ$$2)j+qjoi5MxZu$4E1K$m{N93Bf<{U`+Z1(I*6FnzEWBc7f)h"
            b"KisplXL&-<M-?WE?b<U#1DZZ7>9L0_=%Xy5BJdEe#ig7|zl%8Un)u@PyAty*eP{u5tM#*+A^s-5#=M`oIlr43wbz)R"
            b"A<jRO^UKdP<)p^+3(X5pvKK{(ExFN(SV89;x2xy4qNOp`p2Y`hW0$S%8dJcX$Y(9P%d*wW7H0DPvTc*QiGi;%yUUg~"
            b"Chwn1wDy)0S*phD6;BnUrLs9ojNr4I*>&wk244MkQQGxZnBAi<6Vub~MM<Kd-6PX{1;PVgA$jg5ox%gSIL9XalEf4<"
            b"LI+U_4!coD_g7S6`UU66c^+>``X5+IaE6!~uej|1${mS0AUN+vmOLfqKx1}gAML(h*<oKiO(ad?wn<>UNW%JQVq$i8"
            b"&skb6CEu|*?Cz#XC6&K*q87+m{T9%+uHC&a69qNqslbd*oo(EGKa;k1Dr7i3)!G}K3V99(qBnO=+&Vv~WG*-yJk&KF"
            b"oESB#-_#ouocpifsRQaQB#go5NZX(4oZnuCBU^=9;p&C3{U)*$qM=$EMT{H~<78k!e#xt)`R%&}<P3@S_EWEYX8QLt"
            b"+Afcs^h(H!|9v}3oKe=kFPd@ax0YmnebJwTmi#iqJ=1;*J9J@sOnODh9|i5Cir7+3_i6mr%};MZd#s*)-ZnZ>dH#OX"
            b"yuDVt;s=hs51QV1y7a38t}Q(v=c(D-d5_&+J(9k;4fMjK?Xjipg>W99NiAyL;c-sbluabBFt7A_7B?GX+F0Uz>K?6Y"
            b"LD9la1Dk~OR=?!FR=mP)#Vh$Qr|Um{5G&X&Qo6JD80>vKE@3(9r_gK6xYGZP$BDvJaM{At+0J2B!djpCuNufdzAiYg"
            b"z4og_{QkVgj4qwjl<FxgwYKytz~OU98P$AlD9*pEe=8U-JxCO+N-f{`WdgNVV^pcv9!8o{Y6D>ITz?!_P&@_r5}K6z"
            b"Hw4UTUoGpBvKc&Um=#Y={665hk1)$OPK>Aex6sM{jnA!Ku<`1*fRAi$QX7*Sk8KW;Qa}m=|Ln6>y};SLhdkbz*Ylv="
            b"`CdkF&KUE~$(&X<dSr3w*DT6A*Vk&8To?HeY=OOJaCK&R1G!f_mYM21^0$J$?A1g;rw_coruDG4W?{zHA0`%N?R7C`"
            b"B`n6B9<yto%dxEQ`VhY>7-c=Hb|_&jvo5>#x`R^7@DOo(-J+>V*(1)zLrlSW3A70KM)h<baob;;=2di@DLkiuV@n=;"
            b"cF?w`XO@SFX^lUST2*iv_CoDZP0E`$s(u+uZZ2>61J#3Tum>OOo-O+q%K5pir5ZDqQbE}`rCgNzfO5aan5~}N5VB3`"
            b"Hrn)$9T+hWig`-Fv1!T7Ho7QHX>Hpu=+_=QG1DyyV#evMC86hAOSYc(uX8Q4#NT*q%~lGMoSpRc>}Jk->URN;<?Q^L"
            b"(EJ39xP4%^`__nqno*GeUmjWSRQgE;V@p~r{|%w}$)3>s1nb9B%Gxukwc*mw?w-xrL2vw)qu}^+_fFRF=Mj90F?>q3"
            b"UWTjYkdeNBort3tBmI^f>9@#{jw7+pJra`j;z;j?Z;UuNm$f7MWA_-@2mQEz{J4f|OD9nN$X&~{=+R9nF~<)D=i`U&"
            b"xbzs%9}CQT$B6UsqmoaBc~A0u4`7y$5dUMk)tC}lc<i-*F(>ZXH9~pzOG<sm+AZ)@;Nep=I;^rbhT;P;h4<V0UExCn"
            b"tYsiPiJ>LS13*16JcAfJNHdcL8un=hmL)w*Jk7)GjvhwdT4vzKX6Ydx)o^$8bnYJ5P5;Ot53)&V?V9pdjZxNE{B~;I"
            b"+sh8C;P=$@RzG6u|JLy%hU6`@bo8Z@^DRtYP-1$FhZxFo=vKR>;>$CQe%HZS@;QF0$7%6fQ2HdNT8;VdT6m0c(*t>q"
            b"T=HPN#%xX5@$Z04a>v*g(0LEMLhqxjh~wM>*jwq#cLX?V|AKPhe%Fu9!I7WYkvYkmapuf?QdymMmmbwn#e_ST#QC%;"
            b"KKwkQbB{leu@;OW73L<0*?v$)fEts;SqWY8>?}P5P-fvI{m!L_nnwQKl}{@uq}{!g)euYdgX=D->=@XV7XH3<<6#YV"
            b"r3|8MUm8ZC!@6vR$%wML6n+ZhnJN-n+dHxFFxt6w^st1~X`D)j3QEbV5hV5e&eCIP1COoS3t^u2-AkXBuwFq(%-WH#"
            b"hivab4cCr<_Uh<VKmC>S>FyE8c<<?Yvm28C@vjW}`l-Zgoe0b?Ysy=o-VE@>d`irbq96Duj~*KFu-QAR_EH|j?fBHu"
            b"M}p^xh1orNT*KwMlz#fK_IN@<Q%=m^EL-_Wt94~twgBap<twsLR>2Bm>l5gT)?0RTTEk^I<18Obc@81xfyFaB8i=#;"
            b"ds4Q;Q_T%&pyUbKvMk%O>}d5Cx!0_v-6HQWq-V+9ODD1R48N-3&Dtwgdo=3zEwx7jC~pCe@t%D8UP<#yfPYv*j8S7&"
            b"W@hT$pIcxJ`<~34ya#eh%Jcl7##fm4049@rG;l9Q%Vxz1*6O~-$jHsX;Sy+tw0s52RwxKcLD}|eX}z^uT7~oz`E&xF"
            b"R+vYavmIaEcvQz-YSasev_Zz|Q{%T|$o~|K>&LCQ!JRU=!=*LwsDxA|fwK~EW+bfq1D%n$HHGsjHwF&X&(XuyoD2Kx"
            b"ff!Z(HZa1f;|hv#%^cljB!DQ7;0StHL((RXtMN!-xHkDatKMCdBbvgYoJW2sc1d<3gPW#*Ttb_(iPx=o6r0@e%(z=i"
            b"EByTLjM|&p(lVl4F4kG5B-FZQ`S?i*F-GVI!1-CebKTvJv(QOt|NJqF#tS))2+Ha7TLk3*U<Lw?%ot;Ae#A<*QTDaQ"
            b"d}&||JRy&p^Oq=|84&V=IA`RN)1d6_?rm9Rvm+S!4D8k7q4WH6;fqe|Qw>!__Y~!9ZJ+;M+2fS2uvS35y`#T(=AYlg"
            b">mcK|F9Tdq#wC>e`B~qhrNQ<#-IDi8%xP=RrvmCYS^n<yvcrMysXc#gkZyZ3N}68v(JjQ;#`|+$4F1#OmLqR&(3A0_"
            b"C<~n*ofg)TjR<QwJdH)aoL17x-w<Qt2Z(au<ZM4xzcD?;SED`yBif(IwDXqD@}+)l3mra*sqCVB8kDizZJDuDH41nE"
            b"U@nyKPNA_aqDL-7c8^>Te)Y&n84>xqvR^W%m*8s&#v!mRMvJ7+H!xFc+^QhfPpWLpUO|t++)8qG&Cb$pcac5sT6SL9"
            b"wykH(N7%o36W={=8r)EiaPk8xe$&5CjjRRE|LDy8<GR00N_QqaI~uq-s|-KDWD=utQ_DIYsIxQ!D<06$-TRtm*PBf;"
            b"aywS<cfj0Q$(9`ttf*LEESZmM>q<q;=8mQYh}$5-UzVX_C!Gx&OzHj5Hxu!#MAP#2V{poDT;A}r7T3_i(3};`$Vm_J"
            b"`gGH|`kWrT`9b6DvwQ+ZYrRB4D6?JmTtuBM)F%cVnAm(eM)WnbC?|+=0&-&G44+O6Jc|V=Cm>rjVW0Av@XumN7+vor"
            b"eQ;})I_Eh}Ka&#wI=BPJ)&|C4&J&>FiL|8(f?ek85(7?%X^fJ*lipoIXB)1gR$n(yc>#QEofEsE&z#>~BF<vDPK(8e"
            b"GDeg!IEzxkdVF2CZ*?$l;yM>YjJCShCDeU%8{G$j$Ekay3rrR(XksQ3-ZsYI>k;ldO9Lf7vwC^I#^9Fn<WbPL)hb&v"
            b"^nm5pGANAJ;oU8?E+9%_$!)yiEHDDz-OA9(VVi!R;Jjb+!I)wux~^|CxC{CPw#)7pt$%xzDU5jzv%+)$f9omWY-23^"
            b"4aE7iV*I9e<*vuwOZXhxW4ly|c^G5Lsb|T&XYKB~*XH#}Io??{H>Eo>OwmsqoF7U&Jf&u0`ohMPrNwSbTZ<`+f;}?z"
            b"Os{$q=enWoxPo`LdL54Sf-}8F|2ljB_%S?<7At6tzPl2C*F{-q=1AOSA)vPxtQI+HvG9~Uq4a*rPP#-$9>V`&tRRKq"
            b"a(>v5v)G9fv7CV8bZ-xw-hYjE;#yFCKAjStSLDzuc-N$yc0v!&+M2Rx-AJ4a7tnjsa?Ym~9|fEe6w=P))S~Nr9raXW"
            b"9x^B&*05NMCH-_Sh8FdC$BMp=r$t}F1|D^|z5IyX_J_Wi1@Ye}_~V(v_Wx*9PMI$_l!aCg{U;J1&7c-i{>(gO>f|hG"
            b"BxG@(rGB2WIX`vKV|<ON_Ppx2Ztv*Sb4Qtq4fen7UWgj@0;3ecpPs*J`bSfGP0`qtPh$mz{hyM_OQI}M%a<j@eeLFq"
            b"=#NTzb5_mdiQEk4p9Kx3blM)snAQAk$|D{nRXZgQO}SfR`b6a8)4wzJ@K8RDnVj9Ns40W=AIhJhPs4Ir>3{D?SpJf="
            b"mt@wW_6XY6Lfg+Cpx?8s!o)+$T}64g<+FUM)X^5&EmHUapxlbpegv_LQPytkIHcu%4UB}3PsRR)%u(-+I5RBworUR?"
            b"z^-Bir~BS71?AC~F=qyx7PHZN_fG-F+;MQtVwnCGnql$I1=zh3zCH4c&?DSx!ncdDkioq|zi*d&i?+vh`CdKBEXrNa"
            b"E?%uYQ0i9jI}xXZg_}>+Z?%JCQ<`|V%TrkXj~Tm=q7_0{@w5|AyT?yi?|@8i^%jG2;An3s|9a<l5ACX}Jy3AoSne4y"
            b"c7mYJ1&1x?E?e0PcsGA<;M_YFXM3vq36s%j6tN`1F~eRd+bKag&7uGw>61@mY*(ngv2O1Luige)Z(#pX@7Ut~N8gU~"
            b"w0&Ne49S+bbp(DHVT8U}P-VRBFK$dw9&cjdAx7R29Y7ySDRY2RGuRU%134inUk}JGx^tVa%e>|5;2wYqQ>?Z!q5nNg"
            b"a!;$Xruwny>F-UrZ|#PAZ52k`#A|6r*Z#WPBZE71CI;alM!<JpcaL$Yx5>`{{m;NU@m=Db(4V~?!BQZ9LcUd6^iI9|"
            b")=yu%)a!K8*PNCBGm2(5cpuzLQ|5}PoUJF59G0^sdgNWX=ko3vBd7g3>rLAx*<f1RV$JotjxVm8MNZqt`E$mb^;mv+"
            b"ey@%eh`5o+RHHS^F>ej4>Ay5;SHH157!NQVz2^N}ul|GIzh>J{d(MyIc}X62IyC&;>6g;-pD;B4XnHT>TAY-Y{T$m?"
            b"u~%CKZ9jqrQxc^*0Ml{tx4HTG^XV)6?xChEekTgn7&!|oxRkxxVb7S(?;K6!i3kBH4B~8kk7)|$-PawMLh_#xlD})t"
            b"rx;V?cM;{TcP>`5>M?&-<=<`csKMPPyOHd{wKNIRGy0xL+3H=k9xOiUx1dLy-!<_NBYN;b64ZltUw8Ar3o`BUJ1-i;"
            b"^ka8R??h0-?8KLmlk%?2b=-Zbzfy5md=Fx;{3^s#{Vj~+zfFQ<Yv5yjoQ<|P=$(G@xb%~8nB-ynZLLyIr6dZXo!=4<"
            b"DH8?78_G|7U&gWKf@wZh*Iw1KYsrIU&}(7SCtLUu`gWsi4%p9Qyj*>w8cz+ppd8dUU<kVvdDJIfi#10?-3yM<WK-^0"
            b"{e|>a!`-8&KzmO~{nR54(C;0Y7>bY9hJgAsxLaeW)FIaGpuQ8>&W)7$Y9e1D-$@boI!ZVtUJBR=azw?RsH4i^e;HGI"
            b"0ch;RCT920yE`UppM;D!e!L{JQXs2&sO0%KF&Z7Qf*SL06s3GKbV>%&Xk)o6QS>a@<2bB#OsFhbRj=N~P&rA<X6h_u"
            b"eK*KxE18xj#M%?_A#8O`c}PZ&gv?(8xP@Ef*q0&rU~eYjg~;p8pk`vInZCF0%$#JMhm8H-GxBJ7N9MI8TzZ#?$51S^"
            b"S7I`PGP9$acYR;Go1m}VP0-iw%5U4jlL-|@c$;^hxFx^)P(?V2xi_?T{1nZ<GUho3zE@!^-%CBMeDxmk)iz${sFND*"
            b"L{fgY=6&Dzv-KnI8a*~zYG9oD{8?sy|L$kYPR*E{{~v)l5^#C%G*CaMNI$0r9%CqaR}_&Qig?NWEi+fY?4o*ik%aav"
            b"DesDL%$pP+Ev?4*yrq+;tg#sBWg9!h9z;LgJCNV+J4k$ykLv59A1w^B-ig&~7-P}Puf<J3zfX>~B<2)xCi?yG)En!X"
            b"G?iu`rt-9>&Ug~|N%8eMpO!4iYnfqPQ{!Q5Gosf{4gZ{@+WXUH@V(RW3wq*9e1lF$#a+a16zAPB_+lEqv%<BLmF-<%"
            b"y|GArS<gQ=#bn!~V!r0{=f5ildtn>>#!nR-0{jMme#$<8RPFGahB<(c8^tpxY9D$v04ZTxFb48hU&K~$2<?IK-K)?V"
            b"bD~E1+Zf#v)1khJ0PF3edi&mb`{3*3{dDOhO{}ke-`_F%bclLqNc305v%>F~-#}+ruPkeQJ$xy1Vfy0p&>artsA_3s"
            b"e3dnU^!2<Z@!78ClkHX*lLJXv&s?{wx{#b1lC$EU+Vby24ovm^+@&2&pS`cX^qS}|Xv>*YwLRN8aeV8%kG|Pjm))_y"
            b"EvvtUTKjPIwb>n8hZ-+nl8CwBL_gh0^xC|TKd-E41ZTSHYpM|D#O#3QpxlTkvIC)8u3v>^yIzdnqYeo_mJ=LuuWUIz"
            b"&st+GW^kiw<j**mvWtFq0Zo^H>TeN13KJ3hA)ieop?dn~0Dle5kC5{Fgly2eZUPtse3zI*|1E$+?_9P`%-xWlKO15#"
            b"<v;_JwO>P+ZLj@YL$>W73psnd480oL@Ww6CjJV}qZEp}|JE^aCHrVn*Zc*fpK$_8qe!(+mXpGYqN>0E0SgKInQgu-@"
            b"8xdFMv(kKLe&0vVrdx8TJ+zWA3+vNo=^JD|$w~P$U#q83`oHx|(WgyhxH31}>j%<f$!FW|(5G#p`3pw~U2nWcVW^oX"
            b"B36srjlAdv!>8rmSb|?8rPU2DWzL9an)&e1ZxeHB_kZCU%a9Wpk|=sUyw>yRZ?~goSN>;5!=c>p8uQ9*=Q96{z@Ga!"
            b"lobDG)1Le3^EwjEOv_CB)T^HWJ7lyp)LLfiCHm=XdIzu9qQGdsz4kaQ^>Z7xn34ObuSUwt^&9on{50bqSskK{dEm|k"
            b"wO566dP_uBu!DY6CpTcW5NG*1M7B-+UO}AI-y4YAzXkXRafrZg9Ob@2;Bhu`gLoP-@|nu3tPrto4BEJXbh|<57Wd<j"
            b"XqP|l<X>3~*{cr<w&xI`=-t2L=BEtJ#c@hS-nv3_W$m+AoYhbiC<7-;$;pXr6FVBS%B1D3^8-U-4Dz)!B+71h$9NQ&"
            b"Z4R{`4(HGs@l$`606vYqtv2M(+_m%bV4)Gk1~uQ|vW!d!CC~PpSITXo(})<S939qsyV11oGh%J@y><2Z5umq49N9u!"
            b";h&u;3>DY;cVqkB7_ZM>U-Z59iTO~R`$U}FXXwX>BthGAMk)VjYL-|0wpP>mocZ%D*;s?{vl*f5$0)2_3SME<!p~QP"
            b"uKU{e0^b97(s|hf&SR5#zqw_)LOHj}>a^aeeDQL3xmQ=;RtD_((qTV6yYUk0ADZdPZyV1`@4R?+^-}ZSu2+0EThU(U"
            b"v-Rh-_6F@%-~4E^_?@t$sidhMa<p=sZ9GiH=l)%uW|1V{uBuvk>{@mj$Dh;XPs3vD*yhlSQm-asW*bL=(SBTTHaWym"
            b"k7aKi^bM@g*}sEE;;iSXc+d+Pt?@v@Bz4LhpX%RvGH_>X27%rw8I;iN69&F9>nz3LqiKkGBSk+*Xg?6IH;$`~R>XBJ"
            b"CgmtK-y*bXAN1z3-WQyA1iY~0$@Ph+wIwVZlr*CN4;-h5;$5MI`m2kwy#gL2Hs(k5T`}>Zlug1sJ(M(uNri!PZoF_0"
            b"a6U*l?>gOn8C|n;<DoV`dWN++?`VyqnYpi6TjW$jPoeu`Bx}A%LhBu1U!C~;-oSc0JFzgKl(Sliv{^ySZ#^4oMWHPv"
            b"EuWF&0x)6M;<b$^!StBhZHI)3w`>tWiKnTzcKI|*iMBvIpwy7c689U%Az_)@*>b)e5IKmpyC@61uddYmtu%JW-~;<2"
            b"LpraQIJ$RIU@Z&MS4cR3lnS2?3`%V$;;Ddr7f+)`#K(GS@?4kDwi6d+lG^ul+4zdvdL5g&=+_<eHfNiU#_S~2-WKQV"
            b"+-&!@+HiJyv(yEtr?|(*3~sKnNo51>86l-HxUR@CQnrAtN{q2Oc6%yp$=VVk%ZlDCF+Ll9(~`u*zX>FKvzAauwd0(%"
            b"*BzE@@-gs{Z%tv;2w<P6y(+bZbX#F|63(suK94#`aO~uHnqE%sIQ#B$qStYkEq`MBkO~%lF>!g_k>nN=JY(=w!(x30"
            b"d`L&)O*jDXAW`d0O<&<P<^a@qn5cCn9MN|yj~68hx?+!xd|E-nV_Wpe!oYzM>uXKfk(dsk)R?~Er87`!S<)<nQVPT6"
            b"Z|W+BtpH_{nkU5AdM<0U>|8&kFtiMvdPT47d<<6lR$0`#(Sj&DUa%?0l5z|v$C6UfW6mXhVMod)^AZK@r(@?VsjbUy"
            b"OAJO$Y<Y$Pvv5Fu%fq@`No8Zw18daehHdMSm0viNPY>(cNc0%d^lI$vkas}&Z^pp!uoXEhOz(Xhjo9PYZC3}DwU}f4"
            b"K%Z!`r1I5!;HXzq9!#YK_3F96V=e2F4~&<nRi38g%npXXLe|yno-4RU2tAW#<OE30cCNl(j7pTfOnVZ(W9I`4OpeEk"
            b"w~h54K|Ly`tUAq7GDjLe*&)YEsD@W1gl|0$(OBcW0i7d0IJ4ouA!pk=-u>_MmiK5y)AxDRpZ~P8|6OSq!;?1=p-73m"
            b"K?~t2N<L=}C8cNecZD(Ha$>|$n$PK-J5NrJQ;M=QYPHo*eZAoCubkjhV0seMb7f9AKEXd~at5W}4)YdPioFU|Z$E0{"
            b"m-5zrjA}b4d)$wx+)kFdR<Z#(1h7)3GDyy+sp}@Rv0epFSyR)iY|Xh7%FT!|qLhdM(rNc<=EVHY+eyisQq`DOE6i;$"
            b"DyMK}SZt^@Qa7aK2s0!oF@`FI-+aV#mYU@^(HwdSJpDc~3wMcVfx3+?2b8ehP4HCxzJ@#rzM*AEL>g2qK}8osBDTT&"
            b"A&vhXs4i&ZHfqJ66MhNbE4WIG3y8T!XlBTs5h&=_4AcXDqtG9*Y%}IB&O95T(MR1$7&FFB>>Xv0^AgfeOjtgA-x*sA"
            b"ECojjUR6PR`#z%dzeV_cBrU%E&wqm-_HUa+jYCw58mHTAOT+I2`s0(Bu!@LiOAP$v3aF8KhZnZj@Bd@e3jYm+{@a-S"
            b"w?4LC3$$6Y#DQ&(5slwF#f<2VvMVU_2C=T}qfvwDBf{hP*EKo84d2bh-$M_j=TOE(FHo%xJ>xO&bt^TG;7Gnbe-8bq"
            b"^@_VqFZ=5{OZ~U!-wEX0@vclqGws0+gY$^7UWkcxP^ixH)>b`g)OVxE?L(Tak8&b&=#Pza@4P^Hw#eJFeoAT$%jpry"
            b"iXs%{=8g729BXi7Z#iLsp=(=eed^CDN8a@>wF=%wt4K@_;VOzkq5V*+r`)?<z-<|NbKR?m8(!yLYn0jJTev^xfc1}M"
            b"yT-^o#6(X~-vOa~MVGL>F2m~l{Hf@16|JdP*(=s&Fk)j?88#3zv>HdgNH1q-Z?%zUSY`B4*V}5p$K!jgn30#G@OfZ<"
            b"o~oC+mk+O2{5OhFx3P87&EM4Dfpx@?AO8NIVm}90*`I&)b*Gd5)mMM)aQdAyFAu$#`EiT9I`6yJKJi907}%Qp>EF1%"
            b"GGFmYJ(!B~tBQY5zXSE*@4t=<_|?~>nzfwS6v@?BSNe>|r_Ww%S91RJ58^x8AO7KM>noNY{wFE_H^N$k&6rRBvcUAc"
            b"wG^d9S?`GU$IqdAL;g%`<jqG7y}IT2*vPB-S^2k!i2a7%dA3W$FcFbOq3%DA2~BQ$Jz<smN<FJ!mREGForQ-iZ20$|"
            b"$J0uE_;+8|Uzio6vhsx5!j)GvJ@C)J`J?|(j6-jcHxuZ;?|Qb}a8Kd<*cAZVc*`p!=T~RqEh}z2G4z&Mfmu&aEXw3<"
            b"hPON^zqORK@s^dJJUb5=1?I!s?{!l4Nqtc$)Vp?xodr%NneuqeJZ+nZh!Z{XqaZ#v>c+(!MSy*8)a1`na`KHF4$~rD"
            b"Dr%iRU(gY+f_Jvo98b;K?_7FpVeVdf?D_V3SmwNwj<d`@X&hzp{s9|r(^r^1i;|Y=&er#06SIGP&5H3xYiot?TDiVf"
            b"e+O`~wpPr8E3Z9veo0VhqmwS(c-#RP@g>1azq7pG(v9B<{EffW-yA&tTY))#;yJmxvi7>H{r~M~%%h}$ckOT5miS}+"
            b"P1}`YfmuGXDfdQC%dgYcn8PoU(AXn%?dGzs*M?Fjho_xRpa(8W9aUv5%;<@&`O#^oI!CnQ{I0#~1@V>MC;I!6dr!n0"
            b"L!)UY*~;(ydS@#?rdcH4#!u!m^0fXn*VGkU6!Hc-pL4VOklXQJl3%l38n}|{Av(!w$jR7SzAF=72_Hp?J>Dbv&GCW$"
            b"cB=R-#}1;Dt$<&WJvb3D+h{Pg_T}R*rMG!na+c#Rsar7`IQ9aZBk>^W^x3gWGaGJW)${%iDd#)@j&Ndc#*hC!ub5rd"
            b"e`7p8OSau&o!e)8p8}V<((F!#65nI`4Syyf^h;`-)h?eK=EJ%3d>i56_qD07nP5JBzf~~aZQ*|h9P$snl?$I>Y0sGx"
            b"8)F;uTV0LsQFj*g?DN==vgekn=c(70trs$m44%E{M91)#vyxi{OMFk@^R-`z_XpP=MizYSp{)(ox}LAqcQU~<>B;v@"
            b"d%XnWD?Ya+4TO4SRM)j8%HCPir4;8onUF2Ip`ME0C0u%#NEiXA-|oDw-~H5lYD`gku{J4IUd4QRBNKcsNe&X;y(BoR"
            b"b%%x?tLyptGzs&KLX)~|Pv7%!JNuqmyCoHb96Fi6jIvi^0edlC@o{8;t3sZ%BU$fQ)xOp%YLC~VxWeyA%+gxgsW2tp"
            b"xuPuEyQXVb?Y&*BC?Nz-3(Ve@SWDiOQ2o9MR<A-2qV`^=hSvq0RI+u<rz@}h%39YfU)L6;YSES;R+?*_YSp<6Y|mbw"
            b"s^8V>=~gVPOF(<w3g}-`>(;-OtH`H`y`F_DT(PRMSGYy%R2wB+T6<NrZtYhZzV@W-1%XM+)vmxS*RaIPm~-zyM6)YD"
            b"J7=tRt99-kkZ|Shlf;B_?UpXd-`SC@SFVK>Tq@wKvW_lK-isgTF>?8F;>y(|Hy%6hwYziuv3x4}OGDQxdu{1~_1^Ka"
            b"pl`hzl`;bv9vd<g<L-v^+fvT*x1`k28egESZe#5gB_9Q)`~X%oH(%4g73DtSurJ{)>7O-pwQl^{!>Qgz@f4I0(i{r<"
            b"7|0V>a4aQJaI$1;W&*~ql7Ih(<}<k=IFzvFP_%1Lmx3HLy@fdzaBuW5(eSA!Hw87XW~+UjEvzs{vcL9ZPXT!M=&8&*"
            b"J+0|)E!o`mjx@L8w~+1V?+bWK%BEm}kxzdYD_<mdo(jKublS1AG@Ae3@!!X)6u?N|C4Aj(nI9{mkv9XLP37)77$dz("
            b"RKvqlOK;iUsnp5Sq=I{;HY9#jX{N&LO3ZGFm#vd<ceJH>%BR^#mr^uQK~ul=Cf4AxRPno(s=`!I(i{$$IfpUmwL5Fl"
            b"ieA%pHGZwan3lN*=9hhFnXi2wE2u3~VkEpfl$KM%r}mr@LkpLsjvwhPZt=T<g>DlKVHQ;PucCz6)XDK9J>$syhKBCU"
            b"FqG$!Y{espNh)|(^0`}a)0yO<o^wn3W5hv9B{Qf1S{W6<vup*JB_~H;mh&d&BdswpIovv`@;n;zRL-7HRnEtmC(nL-"
            b"8kyQ&Ij-hhok1!wU@X{UXZc9eNDHsLYhky%{mNzOH$=2!>cr5k#N4WKS(Z+2DV+cgit-lH$!@8WCmjG~p82WMW_Art"
            b"3VJ(hZF(miSyg4r8uzMfb{*kJjE)MLWwSl2jL{(A-O~1%@HTmpp?9axe@;7M^W<b^aE|ec7ei;mMvk>ol5jHWxJKSR"
            b"nTmfLC7mf*)3h0Xk%jL2GwP|cEslLdl~J#AJ3A-rjCx|lZ(`kHVY1Z7x@-J752nn?*O_?}E*;pdSgJGg5W*~d4M(RP"
            b"`WD~4!*%U%%M}yy<fErX_8#BLg7+q-eaEeNR=>;6-c#>E&nEM~W4!x0kIa9UAy3RWM-h5zmtQt!>_}4d*mA~fJ%sk-"
            b"tj;#K*<JOQYG1E^Cy{zOtNXz7Iq;knpU_h6zR{Mir(jOh8S;Ex!I-tL$Il><vJt<>k$Z;=a|=0r;nqgvulHN)wRpp("
            b"xqW|V&-DeSfF}cuIZ+tjJ%nd53Z`+6V{LWfw}7uE(=<H#=(28Ud|71k;>-3~tXSRx8tdB*JMmTHcLBRs-PyB`?6RX@"
            b"{79GW{wPt<nOE%oBvH`D+)JiY-g8if+gm(*)wZGnBVl4<I>QSI%{d-u{~&%BK4FmBoCi9p><=y!@}IwO!D?wP@d8$u"
            b"^G-^qK8LcWhPrHjQ<Uv*+WPDdCC^Pz%jUgAK^JFTdnesr{9z*CJze&KEPKISR#2Ms`-?wG6y$KwZMkQ(g_60Tk+#wA"
            b"A_-Hfb!P39JeZIAE$#(<dus298AL#>NgHF;rTQIO!V`&kV%yC5FE$1Kx0{;sw<gAxWB|$z69p^GYwJV%>2HT_34d!o"
            b"#TbkJlWU2BK8)n>$&fj&_dk`k^r^Nbg*gu}=by-4dqVU+rpK7y3Y+g2ke1~9C$iKhpcKONKN0uGc0M^wJRCj+*7d2Z"
            b"_tPJ0zo$5Sdgznni7b`sQvC-K^T58bHc$VTWZFEXYAk*Grz6&y+NvcPN_YrnVfi&8B#)kj#Z!4>@B?&{@B=ZYz*$CN"
            b";$Qs8dz0{?b+0wa-@4J7qNJWGNw7Q~%I=S*dXE^iH<$e@VEwd9^C|jW*#n@*828L;@%fD`^&7wkVSMv)C%q%-?`&%N"
            b"J8wwLqRk=hzU}KxE3VM>z6~%3$=Dfnyq%0uggiz6raent<+8>Raj&v^nu9q=VcaX?(uP4q-EPNL&CwHM&b?P+3J>p`"
            b"tssqwp=1`b9wqa$b{2Xb+#+v=nYv$ye<#>%&oiI>No;;A=DBh|J87q`;MQY=84|H#Y-AP0?_mioPbl$Y5VK7rW|9o2"
            b"N<IRmM(bi{XIy_Hvc@MSUi`i+`CoQ&9w(}HO+Q%>5#40LzNx<8An|(TD1LX+m4&M<*L1CN2m{!bLD^mxw@#v0)*Y#n"
            b"j#DR1rR^*a5N0cOMrf+`WkVjJ$?w=YUs)Er|0~H>z4N}ZuqAcA6;IQ4-S3HsSy{022`j30(6cKGCdQ&)xN7u!g*k6o"
            b"g1}ssc>R@u^YS|s=NE>)x2sU86<KP<Dy1+GFMeMVtxhkwBX&iff)!BldtBS|V2UO4cRiZTbkD*YK(or2&925bZ;Day"
            b"=DS&N>&8S~{RrO1eERN*fpK!~Rd<e!f}^`?lx@Wn#=<XX$~Oy|PWsk@+mi@NlU`va0Q13jq!0PdmPf)j7tC6U-~Ucx"
            b"{<Vbf>65^M4{w)tQjEm0mMS1l_TSvji9D$>mCtBTFg(IP53@8EWzOWH?alVr<;=UTz0<z*SNn@YZyp2XWELc5@fygn"
            b"2tMOai9FAu%swrGd=$cr7sV=jyy(limyyGwmS6ma7z!_b%kL8{4ty<j$T>uE9ysJwoFRWr$<0XP+|GHqYU_iwu;Mvd"
            b"JRsz^=}S!ahh!;}QrA+AtYU2#v_quyJTdg((tJ$`X8G~r)kHyOys>y8QBY&#8h`Pg9sfu^odpHmnTN?jMPtSo9TZ~-"
            b"jMheoe^wDoq5lPt!CR0y+tihd&@scnSVy<NvA@fBO5Jjg_aY%B^|czl&D=nosnb)d=;<{ty<bAkZPjqz_up2%&5lgq"
            b"Jw*@??+EJ8l(YJy?zf?|lryx1@s9Tg74*L4hi@jQ-Yr$~_tE#4;k$bsqAq;HuzFW?BX!q8eaW5wwO@!IGrkM&e}~t9"
            b"+7LhO5^IW8MlF=R@hPJgV`STFx6lTnK+DfjFGGAE*`D97a)z8#y_oZm!1oCo<JTUcHb$tWR9)1FxWdkl<&m2+&OqWj"
            b"<f)O!`HnDt-<c}45j7dz9QuBvuh`GKme4QGhsr;m8~=Gr4((@tb@BU)nl+k97)s+mtu(*>ofT}eJJ5#zRQdsWI$-c0"
            b"w9B6H@6yD7SNLBh#k!3c`&O+jGqe}lTf(>HqvksLfQ`kc)ecAnjlHUk+1+l}XPiXs$nVI~EsX>3sTesqcy@wLxjI*x"
            b"iGS_JSEpZw24@ZBcW*arm@nLu(0x*9Bqbk_nt3NkGwLhA)$exze#h~ZZQY6;eL8yKLjCpLO7eS}@(qPQlxGG6j2CyJ"
            b">TBAL?`TUt<rje$cWS&UtF4HiEoY9Mc%G3-_-qvqHKa=Ak+7~fNiDoM)m&T4Netc>8`fu@9hR_R+wE<6URu0>X<?EJ"
            b"HPmOSD>y!p-)&b<%k$NPq^%!DZH#)vNbh-`a%zmx9XmPL(boJazf|wo!ZX`}{;HstC#!q*nLVia=&}cnBl$&pxr;3@"
            b"A+_r>;S~o3A>Q9#kh0=4jLfs*6o)%<=fdF7)uk$VF6dmbq!}3}*sD^t2IOxA<F0<HVO6#t4INL_8F&rl$!h7rT$JDp"
            b"_8WrRoi~QyRQ93790t8{5Dy4@9@w@TV~p|=5txIfmI9QbMFXj~Xc!!Yin0UA;X>kU-Jr>OAs#g6P)9goe<70os$sk2"
            b"4n@7o)=5_`2+Tz8$0=Cw7kV2EESsOKyD$X@$y33}#X(Y?iaD=1FAR(`GqohLe@i&HYTrh3QQKZAt(2`Jc`A5ETIuAC"
            b"p#uZkTkoe_w4Z8BrH4`*Z`k+}19t1i>7aZ{bE|d(2Z{MU0^WhDFtT@2ML$3~yintnhSd&{!00`r3)YU6qM4vQqp|V>"
            b"Kq{=gJC+{oy~}~4MS`=~0qlS`4uszjPY(gT!W>v{F=#z#jD5nh(hsD$fJ$Ac^=azIKDVPW1?LA?o_kJt#`1lT^XY-L"
            b"H`iYPC+8P_V(hG$`cJeAsK)p@+Z(J`BeeY+TNO9s^o7Kfr`;qJKA~<Y@C=jnil)ZYXXLaELyNuau;H3B@G#U_yOM+S"
            b"Gv_ZN&KC!XtCtfQSKN#SNw|KXHp+8i5F_gq{CS*LfUXpu6~JfZ;vm6i&%|h|o|@XIN)3%t@O*^}U!7Hx_!MwJ^bSmY"
            b"-b|luyX?R?_s7%A&ha=Q#-o4at^i7<pYs=oj;AI@?RP`U^VZ2dF=p+tyn^`SQcxQma2~JXb^tK<EDSuqN1Yh#OW0XB"
            b"1bhx8p2nE=bN<4R;jbi2hom3V^2@UgsU7WWda?c;$@RE^E8QLUyB<gz3ge<YNbp@Q(^k{svMF;tDBkN4m<z^xJ=O~G"
            b"q<Ztkgla7_dLScn1%IJ_|0to}>k)OmUBA(z_{58E>o<46`!y;rf$P<8=u}W;Ev8UX@7Jj82V9}ZH_q}W_Z;u+z_)cO"
            b"*jKYWT!T2?+1X4gyt&o@eO<0cfOS0?$~Sa?RsZHNsi1ya$1DYZ-%+cT%|j~!Q75<{<+!WyF?bV4wXSNTZgur`FqGkK"
            b"Y3B!JyL46xjX_BX=7MQ<yLb=0+a-Gz^mvtDx>rN)NgM5r?Kn+GWg2tfcn7D#>@DgRDQ@S}d!EQmVMg^EIx6CFpQO46"
            b"+W2;zm5m?lB(wS^SIskhN5IV;N57OA#YQKZIA;vD&*Yp#{;k&T*8t~Kz&5ozkIvXoJI)PjBx<4V1E;w4iE|Ec$7<v~"
            b"Con{OhF;En#Ce?ByWX6AF8>a1n_TgDMzuT(d%^YZ^+xabfOp#?`A*Zy`T$GCTwg4s_o0>%w-uRPT&Y(yHDxk@d=mZE"
            b"iMjglXf+vlWJ{94RBb1w435@83HAC;-lHDr+shT7WmMyGjR*P>_eoxqP-fUxK<vG&R%Br1wNhhD$`#2$Ko{k*yc?~A"
            b"$-t9OE+tXWl%&AC3HZNRV?=&NaAwNmq<qVyG%)yYcH=jb-_`PY3G=KDq<<6qUQWeZ9$Nsjm1a(FkO4bc2NqJ>Oj1Lj"
            b"CH1tT5p^vuR5TSV<calY+OpvSfZx$KXBzkg2W2h!o2lq!1)*$jE=WsQ0Jb49Z%MfP9Vy{=H2quP>08QjoKI_vw1*Fr"
            b"H!vv^1uKlAc}v##W}4Mdv{yqVk9f02!4(PLN~4m$1?zWw#7cb2x<&TQRKJ^3>n(<`ews=Qf?KZw4zEJI?DxMAzmr$N"
            b"n?Y$-LQt>$7E)SDE8i*tZw~>yvhBD2hk^OjySBwQ5W;%}yC@#ZiD+%ec#3P}f5Cj)TZ{i3<~*XE+#8Q!jKL@JMQD)!"
            b"2*tp+5oToKd*-`!>No8D+l;lwi1e0Q;JX;&_c$HAb7GW&?*kfbBv+1Ge*yB?f04x%|G_&=-&x~)IdoQUrB&Hr1y|Mw"
            b"o(!$V*z-P}BXwo79q$(>?wqPC*LvBGG*WJ<^JQ*)dUmmTFL<E$tx7(Fq@sZsRm<4mY`=+ozRU@OtYdT;z0r*HX<!D%"
            b"oA|JlALDrn`f(a(^lr7Bp(cJB&@W>qWu5nE!FgiHDKV-0ES748*>@_#Z1-KitPAF5hZd#E;8mP=Ec)|^zQjlgM+*l!"
            b"Cn+&7Go!c(Xvr@*bijQ_D?kPXm#i~jCQV$_%efy|#?^L@dshTwKP4Qq!JIE!_zBz(vh10*C}<~eq(jPy)YSy+Z)!|s"
            b"KOJLlPS&0d92h|fIUm$~Xl?sisxg)fSSPjjs5q~9=|7-2BQFG7r?erU*%tNG&`CN#R%&Yi(sa_wN=JC@ACT$Qakbgf"
            b"4^Z6x!GhgiAD{?-1xV=NEd4g5S8D;aQdkjhm8Q0APMM8T)!U|>^wQLPY@4@Dy9B1|jaaCAaYJvY@ZSy%Y5ez)`=hMT"
            b"JD=O!yum5kol%YX99onU5q{KyGe35n)y>``wkBh?<ovr_pbR6g<oL!C)9<a;A3q!;N@`8yuYJU(jJ$GEl2d%J{9|w1"
            b"L)**Y#^+4YjM?1AGpe@@|FN`RPL0uX)vh+}#bsfsm@yXocf!NG$FxY>80m#yC?GhCzM56Cji$6EcD7w%uq6C^!ibTV"
            b";Q!6`OAzz;j>EV0eG0xe&S&b|^BJ{t<i#}O-@c8bMj5%hg@w17@0xknP;c4H_s+x5pXKZ@X3u?N_RQE}w1~PdXtq|w"
            b"q2xqm;}#x%?A216bt`A}+9fd5+V&cHx+39*m-8Zk+eF!+S3=Bf1(fO{{1V{20d&<x`&JuX8KAV7lG+6uBIv(uiPP#X"
            b"XjjDO9ei`nHqj$E`l9}>5xoF08$^3^LI%$5Pt+bICApsub>@w8-_ABcIrQo<Cv<{a$I$?;m(l}u>(r2;y$ynLgW#Vt"
            b"Mi$0Uw_{-p_4ls=?MnTvddC9guQ+$KcD=URtS<ftf*8Kf!6y>?1P0r`|CY1RJF@)u$ZdEfpDlm>NDs9T$|v~8%XZ*+"
            b"fhRriIE6b4w;?4u#fs0z;*%R2$ZO$y?Z`XIy!`#AYWbA>TttlK@fiJ%5KYAB7s}`37{hPFxz_???-<F6Stc~28xgq?"
            b"er|^!A&1WOIeR4LUcZM&jlqZUMc~{!2Jszkd`r&JnC&peZ0H!t88$;b_4~b?Q41vxydg6u^nV**#;CpH)XUj>E7XYK"
            b"Q=b;-olMCJ-bQ^iBI<&zfWEqeY99smGUlTw;TbmS^ct?~PU^-$-C~~j3^0^|b8dfxdgM;(#ze&22YUfx>a%V4ZTi89"
            b"`}g!L8Kv8i(dszbAzLbFc98r#PHr}z0&}7<vC~Kkn%+)bRzrHfzz0pv9~FEew0Gd(R#2MXkufOK{4)VpKcjQ_V`6Tp"
            b"`ZPXK(4}Y7_OzBbZ)%Kd&Nj{PGa6rE6wNR<p{c_mLmpAeMX7k|-*vsJuGob2)1ot!J~0OjO-hCF<<@Y2xn$Ugqx#13"
            b"4JcbjoF@?w^Xzzcd`w&Fem2lOSYYmyzdIkf3~B6zco(cq4zvB&ulj+UsW*?{96|m0$H>TA%CL~MTg;&y38|ep>|I0i"
            b"q9b4r9WW=h*{#D_yCp^zh;z~&$E!nPtrrnxIVb98wVI~h0G$WtX8FK8ka8ZY4=NsZyc3Edx`-XGwpvZI*Xexy@I4!)"
            b"&yinp%vr^OUhjd&Q5TKJ9F5t~lX9FlVj{-VW_Fm*)WSLMV)*U68E2|R9frrwy_t>n=QKvx>cDupL$1mP&Uw>_XC%!S"
            b"&Cw7u0+b4xv+y8x<6*tS4v6tOE{IoNchE|<!VEmCwlO<$a8c@aO(Dj`dC<`im$lnfMU@*>Yzg@km~{cYwHWkR25)pa"
            b"LcW*Z@BNgBw4nt??ra97Vb>iOx)qiN#%AkcZ|h*$JD^m@q})jYB4=~F3_Cj|j2x?e$4bXqO_;r}X)s1wi-S+Sej#jT"
            b"=q+W-gSmBVyu*g6Qn=qEV$DK9I-ZA;*!5x<&(s6MI6P;>=ls*@UE((<tLgvaoX^i&;5p~FBkwLi>|Jy5&wX)D&H3vM"
            b")pqV}QRvFfUspG<r$SG~hjO0ndO4a=>q4z%R{nu=(y5CgfB0LS8Mwq)zw`aZDth{_P`wd>!6$Gwh=}@Mp;C(kAO2os"
            b"PRIjyKUdJYzS-)JI#0!4v+z&d_}3=<Qlb2#z`VyWFwcN3e2G}+D$J&LhJvm8K9O01r8e1i6>2BVzQV@u@%izehb>XQ"
            b"ceZvltIQ84Bf+=xVW1@br#Yi66-V(;)%t0muU;a2*Y^<~f9>=d;XnNuY3i)Y5RL00Bj3e;M}RtkGpo3cx_O2g(b)g{"
            b"$5B3`++Ap?n4x)oA4P%m{2Kk)!hA-ppe!L~TM;EEUrWtm)EtdmJX*I2?~!}G=rAy1=UZU284B-th0Z1vpJq1S>|9gM"
            b"_5ibmQQ$b`ue&)r6xhN!BQbPM${9OtbQm-I&pcM3oHaH7t<OBrxA1pK{Jy$PUTd~_l4f^^HG7vT^o^<rt*TausILn$"
            b"3^}pF%86C5KSKp;&r#%tXNqn1_@d&;W*#hJWM(klug{!q!#U!A4N1G*$j_`cnw3@q{S_y3OKE$Rk;&wY;`ZK{pWF1e"
            b"Zk6rBL;bdYe<5yU)%-h%IG)qr#x7&6y6PQGoV6`gb`@c|M1QS<-`&98r(|AbTSB){|F-$!K+KK-@EVyv-l<b$)Jnns"
            b"2HDUXrBK`=A`j;O^K)B|qAV-m(4*D+GLdp$Qo5eT;=1Sb!$15}>~HCMG)N^paX)=k!nFP-W@OYd7zmi2XpEq|AMM08"
            b"rQlP@^VQdJg%KOt_oKCBnwDyv<O0UojzRNE@n0t3KvS;E7Nv<>=4flDe9D=@3(hC1mR@l52x(L^p$3en>CeCVx|0xR"
            b"@00Yeil_IZUZK{UG4A|6A!d{c{p0NNM2waDki9D8uj$&X&iL<zMc#F2<n<Ml_u%hqLmRu#vP0r&YComgbsyE0v-#ks"
            b"2^g&RBX`-Vl%_N}_}ax8n-!lsg+CE+ndD>9uYFIz>;J*haDgFxo8n)<?0W$7Jp)tYv+t=|;tDe=ekbX;#yI(JDX9Se"
            b">m{aRQ5JG0>Heik+T!<(|4{g%{q4scC+D^AiKmy>Iu&NpTPrXt`D2Uoq~MUGOWS{6Qwkb^`CTUp^fp4O&tm}}0nDSw"
            b"#M~YJPVhhcUB}JArmrz|+eKN5gH`JIQDR~yM_+0_KlVy;Ea-0?JuNi9bX!vX_|#KlCDm!i!i-KWoeK=aYs|nYiKZ9u"
            b"Ng>b9sJg|J<MHB%JK~HQ!I<^WQ_XHI3(et#dgf-iApZ9S_-(;{Z^-t;v^Vy9U_RwI%jyv!enSlYTSs#W#s5B=vVBVn"
            b"f152Q=2L-z_zJT(ND_bF-EZB-`@{$+WQdYPK@+o79bK#`_Y{7hDT~EKBFCnucj6k>tBeXJ49Wykg4%`u8B|9>??<}@"
            b"`W1)vvf*hdbf_Pw=FQ2Pp1H<rYX%13#f-N0SkG~5nZR6r<n*E|y~oB3D1Hn7ymI@A#d#%vB=A4hGsVh}h1Xp<eBy}~"
            b"CfCo2QrmjQDKJH;NzJFmUl#aVhnoMS_?@J?hfgiay~8hLkAIN>&pge1E6So>YQ6xNf?IZ|F}sp~cKC%=ub5x_J@^WU"
            b"qvEicB}w9F=QL@S73b_7`&S~(o^t-AZ%o!f_<3Kvhg^)2%%wdwc9PK3t+QPpQI!6>yN5H%>cs3k4<!k;o_Ym93Ip-?"
            b"iCKU%6E%xWsM=rgwg}eFDdnG4Iql->firiryhPNzE>@|zMOpkfr&*1mr9$iC^PERS8b!0`HVZj#d#pB`|Bl5iyhWPB"
            b"?6kBqc(sHSrWxmWruIM2e$P*|R`b(X^!pcaP%H8;0EaJP17qTE1IpVL#zoKJd^?D<rxj2Sk>qfK>bf77kk^XaiVw2<"
            b"Q6y|^1gvf}FflcUBnC9AR;k+?;OV;HaC`k#-zp=Dr`AY~h<66Bx_Qc{w*mb-PI@JqfLDR`u1bAg^~j9nq4?W)in4wx"
            b"<$31|K>x+7rBt?!U6r<X6<DK*q2(v-^Vi6_KyTh&UzPBh@f6ZHYxy<c@N0z``f9m<t%NnEGt_OAPxJfN7;U^}=uP#h"
            b"Q<L}29vA$tlC@wxYs@u7dCkBlX<uUcUtIG@Znv?*^b!BQ!UIYhW6@i+Q}S>qL$jSBGf}*rPVr_*{d7oT+%`W%_KB>q"
            b"pef+TfbzbHp(A8PdFTGnDeaw)hweR*#h(;w|9%0Tk^@QZbgl}@0$RHa9btj}kF`zqKbAZ{cJu68HP)C<f08gMEoo!M"
            b"3c}Qe;&bQIA11D+;~I}K{uW_M*gEm_p7m7FL%jN3z{PtB%VI$(3PW*LzYUC|b%>_;eIT-ziw8kDJz?#ZZGY^tZIedW"
            b"6|^o24=`>^?qHtC^L&ha+Q(j>M#*shT7oDOD4U>>nEO|gX?k;%{g@apnDSE>CH0h|hj`&J?j=Fek~}5lr{U5nucbZM"
            b"Jp(gUpUj!7#(!Z@CK8hnoD<ml6uqXrYEhp5<eE>nu9?xz-@=REn~8!1XX9x_f8L@mFu#@f-)c%5<B|UpS<5FtD(U_D"
            b"pV&V0{3jJp(X(jAS;RK*lPNX;<+RIQb<8RJ*@v#t<vC4ED5Z~H&M&AH3f}>(urY4_cB#Izl){*lovy@m184s((tlUs"
            b"?*Y#D3``Tv6Y_Vl{65VqN#gV{QjnHJb1TZG2ZF<c17n^IJ^fPD*xd=(i|7B%DxVMc4)`a{hF(dAjauQ~1z2a4T1OcF"
            b"J_40FzwgbZbEM^S;O{ALa{l*Q?1nsR`MufJK6LN>k=kBIzwfiTae9B<Yek`FF#NkelqEcyy9UqFKEmwxgWAh~_G9Py"
            b"l4mBGA5@USw6~mf@B9_9=eYL!;QSr!(DuI4sHN+KHxAta=gfx9eC)I7wa#WVos9;*U2VJ=Gt~V2n3MB*1)ZGNV~cWU"
            b"{ae-iz?62X{0QTdA9JHxtuPReG0o^{%F$HK`#m;i4w_#?%Hh_`D%z|FUcAV*L0z-*EoWR~vwG*$r|WF`b)uBhkA-_G"
            b"$`kTE6`wQh(|R7sLp|XLP>u@D3i>$r0H)`VNAtN1FqcK<u*PsS@6&eA{S@goSyyo2)tKUT8SuF*OI@~ep%UK#lr_fA"
            b"$`&<>_6~I3)xw1Soz1DvkXmMces7-g_XfR|zG$b-%rbC~DIpb<4P&04h#jBl>a{#|S!<qsW{l!bo*84FF>_Jo5|evQ"
            b"=;=OvwPi2&THBAp=YTSoelK6oy^`Df1&1UXt=sykxbgTa4v<fh$@7HSZ3pMv;G;3aw*FJLE~0t?wAxKMyHVU5<lYr)"
            b"k0p<fGAAU@joK9@rmrYrFT}DJ;`MmC=1Uo(skKzGE0|dZv4OGa3qBc)NrXIDDvYNnZT_(>k1Q1-{uHH~e_4Ch(~`^I"
            b"5M#<YT8C$YP0V!v(=&Uy9&0_uSc^;O8pXGz%(p=+-jSGh9Gp!)Ed47vjZ$uTDtvz(oRV6X=Ly%{XBx3QV~H6f&UX}_"
            b"jUk{EnDNFm|AVzb>t{st^4KkZ!69c^MJ?_6ki@w3!!3oi;pg9gvx9Ooi30zebG<q-zRsBI*Xg<5bE<j$DueQx<NUK("
            b">b6z8;_TpG%%`g*)Rfms=pF^;Q;J@UCUka7Vb-UfCoiSC?T~64jdx7BZH#NDR5hP^v?5zl-T?XsdtAHy&#Dn=P+ldJ"
            b"zsswL-<Tfb0fu>wE1%)n^{Mphn<ca<H%sWJ<jS*2P;RnM3~t)=zn1hHo9HZ}#Qz#lZn!Aj_PNRI<-Wvgo~nPTUdA>+"
            b"(PO-yGu1|#zoI-3DEB4hJ}tQ=kDI>6zX2%UFfly)x5sRwu@-rIfy22$F9h+oW?>uCOrB<v*Yh=!YAnl+Q7t9qx~`?7"
            b"bdO*AsrrrSlXN2S6F_NWh$tn2k%sz>V-Jk4Fq3t+<P+;D#!RKWxXJYVp}o96byWK3HxmWjqj=M%e8Z>zea!!jp`#SU"
            b"i*wf(oYJbNh71T(p4t9nx>vVbT3ggbEZe4*?V?+gqErPnjrvWODo=w$`ro>0!F*~=kQcQx?Xk6gt=6*<TGt>-Nh6>;"
            b"FC_5rDaK4&F^#+{`W;CF_D4wmXeXtn+$JR7HlC`z6}+=t;a$4})AvVgo@KpcE$03Xz0<9qPTRFn7>LIhmgH!k$foRB"
            b"l8l`E`SJif@YR<Sh?zR0S*vorCf#PNUbh{T_R}`4xSE8m=(lC5Ym6D~nuF4QdKJ)Lb;wiUCxCKdVSMsCdfCx;SQ~!*"
            b"U_R40PXOh<#O!<Q2Wx|BHO33hR}%%DGm%w0B@e_4{$cSm-p{2h(;laO&%hs#bRSKoXrA;8Ni*vTx0wm*qsdg8F?n`S"
            b"Ev_Bs3NL39)VhIz7cvYI1>N<QyVaoHEd^2Q2G)qMF}yZTTH3I}Ks?4U=`RwTF9PjdG%;@eriN?G#ldtPUR0EqiHLE4"
            b"<WZOlHs^~{R||mi!c_wk;s>gE;Tl@G;2GqafmgpVCB=uL7cG)_3Ei==&Ee{Fo}pe>*1msH(xA9{dUgWxXIh}LH<SsP"
            b"yy3NNAX{azi1QnW(!;sg$^z$Y{FxlZ0rDw+Z%WK2;w<s|n}D;#Og4SCVQY`lr`E;=t)I;c0+YH|nv=TrLfTZ962Bp4"
            b"nr`j>^7LSd2NGVq;P3{a^fi7#N$&M^HKq15Hs*Y)bV69H^h^5-dJLYInDfAQRUAgXx1=pSE6D|n5*H<P21eB4zh@8r"
            b";WtC6w?6rAiTdAW<=+gc{`lVr^M9R$Q}1l=BUOL?bIABTooD$CJI+~dsx9|t)VgowbTs3{rthS#=REL?&Vnj9Sf?=+"
            b"ejvH6gB;GfjG5PqI5~v#x+M?hqkdDI&9ZhI)o<Ktj8D>=Wz4@7`Bns55n2%-$}NKOx>xcotJSL1UnBlX8yjzGO7R<F"
            b"Y<aE=K5t$J(UHJR-n?#6zV+sH3Ab#_^7Sd2$K%xRh2}RNL*E4P*V4`dz}~bmmTd!_ufJ(xoSfg>A~BectR<c*?edlf"
            b"vz~0lg^eX9p8|hV;MZ?vv7(u#8QWHsy_r_Gu`YPNMU2F^mbWwn8h%S^@&l?=&9i`sF7-hoOD$}%dX{hJwGIo-P?*Ru"
            b"rw<h6j+@)*PF8=_E858v^z^Limkl68iTOchQGW4`#J`)>nA3Ncqa=>sadZCQ2U3&oY5EWT^_DeiI)djEdpOw<Z8;I2"
            b"{wgsK-VyCOu`bw^7zq<SuHQ+7-g<-|cqfWqiQ-<nJ5@|?JVE|>vVI+{J+B*h`8&asUV1L)ixRWon^_#Cq*tFLi2s7X"
            b"uPAuo5;6MZ)9+mOU_{x1o0Ee(KLcc2C^1R6Y^v<}1)=Sg3wq_K<SC$Y<z-8&ev1|EC7XY$@JkYAOv`!eJ6lpeTOP~@"
            b"7o-<TZ6E%@#mYNjA64PYvG%IV4=A2+9T)yBkMpHg1zbrlNjTEFO_vhKP4A#C)?M+jyHx1N4gIbJe{I-o?WVkwf}C%H"
            b"xA9Ta`q4fQMx79IQp&So=YPHF+l&8?;4Hy^G%*-2?hW(p)|IExe$C+dYy13FN%;mLty2c|d#Y5{U31i(a-p}+@#*z_"
            b"Yx-`qKJ#9+S_2#UR7QW{s_)DOdfJy+sXoY4m6%Vidh?B&NtI(f{|U%(eR9>n*m#}A>VI;9Jl~=vk(yZmn)yU(=7D`*"
            b"Uq3bR7-P{tu<6fB%z4b&!eh+TaoXkeZ;h9dj~^VkCAZ4LQZAiL&-m54N^R{?k#MJbkhGkGkUgAt+Cz<h04N`r7@OWa"
            b"^;BaXAV2fK#A}T2ZsGID9w^JH@IOqH#@yU~Xw(QXqSVgxJ&R9JE1t+v`2d}pQk;K*>iWeG-Lk2ifA=t<Fg3owRB)y1"
            b"yNy=VB_QDWi^IgVT3_kDolN;6OzU}8w+QXa0L+RU3oGf{?!B|F+<gG_lM-`al;Y>!MOmH6KcA*aeS>s5XccwfFG*3E"
            b"e}ASOe`~l)WZn7qM#kQZJtwQ5Gjjepdw+rYQgH0$;J^3Y|J|iBW=^Na!!QrV|Hc+|lgWLCPWZQnQQ5g>H&s$CZGRig"
            b"vvVIE?@O9o8;hbaO8ix8&Ue1(Z$Nu3{7>mtuGailv$!Q^!2$BYn0d<Ii`vTHW72Ratx`xcd5Lk;=bZkkbDrUQm#e*#"
            b"61q4DsRTT+F-s>lWn}Uxe&;784D}Dxm!?BT?&?Eid;dOmTj>(OEJX&!qW|}C4S(?w;<lt=H}>5^AhZW{SYvXeRZE8z"
            b"ri&@#yo4IlW8N{VWLCesvDRBx^7QH79}iQ#{OsIJK3i`7viuVu_Zc}!PA-v(Ui=Z4zZA#I`J-aaoql}H@Z&>&G{}kW"
            b"{LyclJHs*0VPLQMb#k8(z29fs0O#aP`>({#Bbu5=#KqS?XKmuw?Xwm=&Z-BWuNZrNwm0wgo~3?5qR_U|&h~r9&w?cL"
            b"@Qu&DwVcgZc=>hgm*3;~lfAP&dR9+spG{o%tbK9d`SQunuRnZIV#{9dh4V1I9gQh|3pny|uAi#km>%PkG?tjy$$3s%"
            b"s@pYt{p?Ja9F}s*gSq+n^W~}Wuk7d(%f)Yq@yPFxit1$^rTH|TY83z<156=*d@_o?lE-GNW7+E1YBk0ezY~eMzvDc6"
            b"S<>Iv^!bUv<R9Cd^ZO=Ve1TVBu6(@H@oRooUun!48P{g}?EWk$CnM_5!Zpi1w%N0e*cmo{{_Q?HXWQl*j^9=c@NLa&"
            b"?fZJR*22*Y|LNJ}6Wa9ev)mW0Y%e~GRTXY;St@pW(Nd~-9_`Jdq=e1>C~KK_ruunY2R#?7p=9S7l{}F*9V98&ROdIN"
            b"%_k3&B{OP^r6qugr?o4yXcR`kB-WV3z%cuwT7yJj4HDrs2wt017!i{@ITQ30XU)eS=Ue)L{OhvTx*#d}cWTW2olcSt"
            b"@4KRXz^6lDY(7y<Is7>4C^${?b{p}k1k|D^>sq!y7WHm??3Q0W)oU5`8?SCKUSnwaMeAg%L8*;Wp2*_AA+@3L0OLHZ"
            b"jp?sA=@q7i9o{h+p>x442K|*ujPAj@jrYxdta^6CshK3*N)kbzX!-(E$abl-T%R!CxG%<R!NFtITgh@!YU`#hC4Lw1"
            b"-vK@yG13Jz%N|J&@WD+1|9YHEwLsk$P>1R_)+)wRlt9jod@5iq55OcL^F@}-es)tnbN8n9qPr6F{!LrA1&xHu03-V4"
            b"R*kVZ7kB}`12ErlM082IEbs+f;Jvw-{%<#hR{#2Dl4y*O<gaU+G4ORQ3r=o-J+5gaZ1V=FKey2A4N$7CPzgs~Ok_p%"
            b"%h64O=6<xhlavt4FhV+<$J?g!J}D6%Bjv=&SPq9=o~?CrnC&W$$3g5J;2nep?YdmSd2nc_?bR0jwR%}{*gk0>$^ZFF"
            b"jp=SzkmdmC#qR=s#^nId19!JiN(i6QWo^ziCI^_@#GKiV$uqlSRatDeh0Vt$hrx5I$<O4T$Y-7%w5rr+V28ynRcN3$"
            b"D4~l3rY|v{K@JDfJ`b3dS&py&8(=<*B_<|EfyDvQJ2>QnDWj$?^_ed9e|<KRm=TMQq7?AI0L*`}Fx`Adp5EVadw`r8"
            b"?>#qV3^1{YnT3D&4DG&=HsIYC{*1A&_Ziv&RG8dr)z|_*%Wcdr@&gIoI?rXV^#Q%Y<d8$WQ^Kihz3_cZvfjp=6`zj)"
            b"=Z{Pbtp{HzzaCul+Y-|Um`~$T33-;eDo4=jM|uQ_-zG*$^(i40rpK61OAcO19DGLdT^_ncN%~z$^WB<8K=&JPpT?>!"
            b"_DGZ?J$OWyw(*&5Ek*Cdu3p<ly>{iJ5!K5v<Wpg;AkJ4TyvF!4Y*(z>U6@b3I#=}n^G62&b6{Z>C5Od$`a6&Pk9G{1"
            b")o%&yyq1IVAXc?I<>Y6~K01(iaeF`~_KjlP(h?KHw#Q`K6{Ua!2S(IBU1M6erX@>EV%WCenKW6Ys`u<Tu`xZXI>z`C"
            b"@AeWQd9RclzVS!BbJu<iu5IH0S<3;)(T!B5%gaIEsIT&zSL!_HwA@-JE@7;G*LYEi*$R>OgEf|z4p)XcbC|etgNt#<"
            b"{WBE@3)7)E`1?2XwhccX-^;<zL3L3si^9M^e1pf3$ceSd#bL@}AZLFqvyuw_aqa`>-@uT!$Qe?<ZvsgDjR+1Sf)aAZ"
            b"`+K-Xjto>O4*&M&F^n4FOqAFde?LO~P-Qv#A>ZBRXIvAaEwep)kc4S$2At=8hCD#>Y$+2vVsYl6youY=+S_9}`B4P4"
            b"vGzLxZEkStBARA=_`5mnZ;0a1gq~>SaG>Uth?t2u?~K0^=%4Q+KTMr8Yv%cLZ!1DuM?LkwLC<Mj<ehQ+bILqst2U?0"
            b"+MF04dVK=_D=^LO=x86s@gui+)Of$q=-~Sn*oslqc7*b4=f{v!#uQ^DDhwx94CQ<i#a9?}mSgs8yaC@TNc|+!Ik&e)"
            b"vZX}Ki6h1-(W!bGi+`J)JmE(X9Pj7nz+d%q#^xw64&<CIX`kJ~<C?Vpcy1#raE<d~_=Gchw>oLd(?xj_ClbCA(7Gue"
            b"gL9%OnT`Huq4|?&-P&_GiT|e(YRttF^772{vxlvCc04QmQ*bBV!?-h5=TF61$keyWrsj*AjXWORqK6;-uU6kZ{OEs-"
            b"3kg5_-|KAl!~9|~OPwH|Cq+yBnFo{pKTE6l&+*lo{-kk>SabBV;Qf%^T&45~Dt;&HE^SK;#A8g&A-dqAoX5Ch$@71t"
            b"5<*O5Vodsvqsra_zUor(97Hp_ha9dn`FE02rMiqPO}E9muMK6hT?2oO{8Ps<it(s;vVG=owtG^XJmGA6vl-`RwU5}k"
            b"oku>W>!lyEb3U9t8Zz1*YSp2-4c!;xbC}1v(%;KeK71IM#Tv3lJ*8)V+0l&FlA-x1{u-Ijjq;ZK+Nr0Z>-72Qq>Y_("
            b"vJkV%MMRC_jV@#6;>QV`IXx%lzAjrEUH0!`>xg1jcf52Nvrp*WqJLk*?=2(3>&_~=;CS8nonYw(Mr%1EW*#=uFr|&q"
            b"y_G!BW8{I{{IU0}zFEmxt@uZDm(iP?QeC1g-9V4pWqUuqm!mY`*ChWpCr0fy@;{tYbIo=KLZd<TN9}m#jHtVr@A9wa"
            b"+W6<8clL=I#iG>TI)Hvn@+oun`i0uLP6*0m&fYBd`jD=7baw;CIRAGZ$QhSy=7qXmFVtqPq5N}bulZXY+Ebx39lwwG"
            b"^z+W`Y<pMGRN3u7N%|G+nNMqcJ;2rPKD&Q8?d`VK5~SJo&I`F$!~9<E1Gvrb?alTwU@a7e!go>)!#MXW%ASOY#koI4"
            b"@|}`q0Qe8eQv6#taVtRW32srxtL>5-d(9p-@-UqEgul+BB8M(pW=^(&^0zAzZUD>%fH{GuFjO4A-G~n^)%RjJ{!0BV"
            b"q8jm2N;b-~EfSaw@2Kn&^)8~i_`ZUQoi+mdnyM>rM9*(U9#|@rl21Qur2l!#KlDmFWV9s@Y~66C5=M-9mSfL&yfhm%"
            b"U4jq9U<pGxM+|9mqF#(?Hm2smIr2uQeh#7foFC_BP4Xc-e!!!T8jpA+`aKxsqx?^Cte&G5an?<@5r&F&V|L`T?e$BP"
            b"=KcKrdoiIqHStVW3iJ5->Nc8d{L$=?9UJFf+vcox{bPZ%(#+?)-p9E(|0=-$cN?|wHsW);k*+v<Z86c(4q;b$Yulr0"
            b"pVga&R1DyMnlonDHqli3cy;I<3tdJVsaE5s{%pBlD(WQ9HX}Z4Hh24Hgq)GDb7mouohfrx^)$1x955eJ!23I7&cV+g"
            b"bAY*#j%#l9P<GJh?y$${i1HHY(vItxs-*#{>_L)1Iq~j>;GZUS&yJj}M*b>qlv(2Bi-u^VY<t%rLqwT-?NIa}J%4ff"
            b"F-Ou;@moY#5uODi!dg0<Y@T;E@z1tO8=b(urfTH(wLh+#_kFp4=AE-vyqPY_=dTdCqljG>Zruv9ibZc;jw7d^5@)?4"
            b"LWYPT+Xh1e&7|c>zTuUG%JN+yq~+veF`r?eRZzC-&%{D|egnYJv9QRFa5!-wCpwB4n8iTL@z>tT+<oou{Xaum_1CyT"
            b"^uiTX%N1|EuurdeG0phD!KQB}d1%?tTCT9i+LcD5@@ypECZh2nqRiRZMXImgVEYQ}RXE(PuqEMhz7jY#-(YhN)#TaO"
            b"1H|+R%Ft|cv&`6#!G9imL!6O*g%~e<`G<iS9!}mYYLvU+NS+5u&dOr3bH#pqXmrGnyRfgOFn<1hqIdlCZFYHLc3m5d"
            b"O7*=fta<D;^X-|!^WXazdNW;A7TTYK<@^o3I&5Pb+pTrzx4LKHBtUz~+ssxRdx#j4hjR93TAts&2<8v+kT4S%dFdnY"
            b"yMtPaGqF@=mEXTm!W{9B8Tq=<3};Swr1lxDMQ=tcH1hv$;2ie`C<Qrux5bF&)IwzgzU!r=XuiwvEgYFK9}eeXpf>nX"
            b"_pni2^EfdQ&B$xvbFkD?=v%00+|Q?vc2)Ywr*V7{CsrSZwi-#u@vhBU<nXI(J^1%i{5uOdn{%ia<$Epsbi0wA4;!uf"
            b"I<2F}X8V%Zuln`B?VT$lqQ^0ZjyGn*I_Wbw`>k$>o(@~sGxfLKNHz{--kNjl9qE3aF@pnVT(>#p5+N(v_STEnlKvgf"
            b"Av^ZV84}KFe>2o4hwkQw_SdX-X@`XW@t-yF|NU8D{QL%yxx(BQi71+%4TFDOz;j5n8sn+G46Mlwgy|D`wmu^Z?Qie="
            b"vf_PjR-8l0u@<P|l}4*DY(><Wd}>AJ&x=x$<6d3~%*XnBgrC1{wqv-#F2&z536*D7`xG4c`L(op3vzxtM4^)Bf!Vxf"
            b"qu4*zIJ3;qJNr<c*-zgmJUM@D4&MzQG9<?|{@dX=+_n*h%5M342i{}Ge~XiIyBg<2eQ1<2Ji{^a?2PVwMv~{PM|ZPb"
            b"T23A~^v1|G`(OMUT4t3oYvY;!boQZgwtgaZ|6-lQ4F8kQ)NA?IFK@JnzA%SBn`s<KNr<1eITsfiE6&Or`{Te_)ipoP"
            b"XBjchV>W!=Bi?UIa>}oUp08N+$^h5GoD*F9mJS0c=fT<U&G_fm78}Vq@76V&c`2*wu<h#G^+j!3LGkzRZS{$KY~+nA"
            b"LPxhhOWgP7gxlwPn^|c@P!8F?%kSm*yB>?)vY{HwXKMM)xW$aJ{5^tZ(Jb{IE<Zy;Vf?j3Yz|$oB{$0^wa-v-vOQ;$"
            b"2WumL8~*&6adFP^TbE&JZSKGf)oPbrDxaG@<c%b!?rEp;ll--I)OzfMw#ZMfEb6;n%2{QuIHkVp)m58Y{zB&k|BTRV"
            b"Pq|q>pA*S!G+HCf&+qx^7a0-MtkxQB`19YL>9^27|F)2`%ouQ@{bnl{zO>PdG6Q{v<<H7~=53jrTAF!=`Q_NpJ_|RT"
            b"X)8ikH0|#W^{@J4Z?B!@`kmr7tMz-ck&=7Y?0JiIXtOo@tXAv((Mp{?&KYr0`>!|pY36Y=Ip$Bj%{L_U)`maU0Ck@>"
            b"bx%|tO{WayNz?!I51+>_$`AkU>$t*v_|@03|JJPTOnZ=jvp0tur+<fm`X93E4ec+8Z+548vyq7Tx0C<c-w<~7du><R"
            b"x@f%#`&9R+l$cCIgA(B>%24_ekIp<#kvaYF4_{jv`0yJsj(+~tA3GK1=imIXLrR!x8WZyk;P8#$;J?u>v-@k>js5!t"
            b"e@?XEx3RL`$cFqoxI+IzzX(A2G0wLDaH-kOk`Xa;HJh{iv)*u~Uh74j<D$Sh>*ajZ{%b6L3H`sP-SbJ6+KkV+tR?ed"
            b"TFor{IqT)T{BmAyF-wM9=Du#xlwOlM%>JsT$E7;iKmN;qH*eO>{^7s=_k{CSBPW)a*7koWYWMS*Z5$GMKY9DOA_{!k"
            b"r93U+ZDQ{#I41m(<9$GHUDU1k!$y2UOYvuaj_>Vy=d!$!C+Bc(#=py^ZzFlACPVAW=iG|tSMqt+GHlddT;thmK2)B("
            b"^_Yc!obv|Hi={RDg2RhC)?WI$`AI%x%+$@svfm4h(9;n?Pf@n<+s#@u3TRO$OKW+Sir*D}FH5Wy;?nz(wUS!NvI0)B"
            b"C>FodSd_{V@%x;h-#ur2Sz~Ee&=fGKVD`R%yE~D<$luwa>zfpz-)xFG8K)M}DaB_>2E$L8O|QkkoYRoRG+Gt5(RRBP"
            b"Xm)ohC1bTXkFRdcBU4JjS=Cs<UJ##YGJCms^9E+AUa#k=E2*DOZEvp^)RrIg)@uBnwZ{^!ky*Y@dNY40VDDj_!x=9<"
            b"blG-#d+Bk5EML;IHJn_|f?Bi_Wfq4~Hl4$G?VP8N?p%L8Hatl>wlIdz$$Xfz$(M#^k~w~uwhH^H8W%3B=tVs<GnV%9"
            b"Uoxzs=i-Ju{FJ%CA$hX>%d_eQzEtzh8wbii$E<!M&iuF49OE(jlhHYYGyj%Cel1i45|FP>M^Tv1@2s73`m6C;W{$XG"
            b"F0dnc%z2V!mOPWKEWoQjkE2G-l6t+9)lg%ajVwdAMqlh@XE0vOHP_)_N`ySkGWUvgpJ`*oO0Y9!hpwpiwBzEobWoKQ"
            b"ztaTo>-kS$j%F0Yhuc+l_|ViX+vjlBDN`hjd>&@DXK8Tm&Y#cW(7$-ObbqUJ?+T7O?-81N$KQ+OpF-hi$^WGTKL_gD"
            b"%8-x$`^)~e+>Y!F+X!JSKen4BuK0iV{c}n2^dLz%ckG0IgVO)KIls+N9EM(vQT@d)6%jNX4b1k|R{vXv{1Z^KJy*;r"
            b"H43!PP|i7<bF(=yxKyLr_L*2;1ZEWd8kkjfv03(SR#{3v2lMIOOP|MWYS+>Dt8vq8>hfCV`I7b0^;eU#$u)7ZPob0{"
            b"{U~xfXPQ-enaP=7CdaY5|3RI3ewoR6Rx>$aS!mu!-+SNX-)K8o-pUeJ?sxZn6F=+IxjUl)-FISt*?Agy@BPS%%=dO8"
            b"Ywvh3o9_KYDJxSUvJL6dA#ElBS(HYW;Ob2wl_{Z}*?9J{A4n%JMD~O8Ex%?_dYkpd$cq^TuG%<q&SPcQ=6xt$<QW!C"
            b"arWGs?a0q6ii_DgX(svX-m#ixEuogsEYhCs3ajZn-hS?wZ=Zg<tIls%@|T+DNIqn9&RdLqNWb`8*^iQT@r52EFGtFs"
            b"f{)7QFw*&ZTcPiXQ1nzSewsGBg#7cdZF+N7vFosPFHo%;dL?i6_7I0YXGG~7t%hoNwieaKirSw#4${e>ou8S;zZW$="
            b"jZC&Kjt5g$i=!w`%(~(S?<72p<!P0_3SI5OyBFGgPl_7j^BZ3g+e^3S$)Rsn3&(mxb;YkGpV92#Z~F{56M4e+H@(d2"
            b"u9$%KW}J+=#^mkusDb+_^RxEn()Q99+V;E_a+bEoYDM-ewqkz#&qn{xul)1lKjL#v2}<_eLGAs(C@@FO@eePcRfo<3"
            b"{26&hoL^MU2WzR(-DR`l{37{7zSXtT{ERq1)0&T_`}3DG>Dg$Wv~zNf9xWV@oH2$vZxCE><ZF??-r)Q9(h<`i@+s^5"
            b")nNKN@A3KtO+VB(d&HY>SNL;fwrb&RW^O9p+_5p~PRY~%7DL4?PcB$*L+8l>ZEv-N_ar<dV?2Z2e<wyE^P%HD#=N}`"
            b"0TJdr-iA<r{vF0Yh5bj|#zk*gO#i2_OUUQo&lopr#jtfN=Jy_-e^+Z(H-OEymeJg-h{JgvcAH1v4*$8gkrVk>zk2}R"
            b"3x7MinSaBclWNy+Mx*uYcYB-7DN}SJe{WM7K)?NW+09^8e)jWDi@e!0^nN!-asm_keOKUW#V=vAxDmGn+S@Rij)8we"
            b"LJ~e@`!8EPUzwBHu1Ps}VtC|#b=GfPIc6~=VLnq!;CSrNS)St?@l*UJ{`}5pQR|xLaSh^cQTx8b_Rzi+i!aZhMlYuP"
            b"ofl|KJv;BM%$D=ZbL=mD$V<)7mUD1c0mV7~Z`}KD(&nG9=Ft1!{lqfN_RRcCi+VYh=O=mSdls{*m-_moKOZ<mIfOR("
            b"@HRKj`A^Fa(bJrf(|8#_ym&q*e+F{Sv;9&@d&%?X*4pzk83oPWF^pRD%REL+v-ei`yM)c&P2f<D8s*YCIrb4J+w8^g"
            b"cMUi*xPOHD?{%T(&76SL4#lkUw11j&P@8<_%bNjSMno^tDlC7-G~e(}gSo8;BE|~q#kN&W#(3Ds)AHA_QKOY_s2+wd"
            b"z45HPu{S<x7Iy`&0=yAa`%@f4uWb)o*dE@wUSx2No2@1oZO;kW{O1SSeCL9HGBb2t!?#{ahwWEVob`y`dP7$<vpwT6"
            b"Y!N?m<{JFB*kTuTaSnd38%>{g_%l>9U-5EpJ@o7-|4Z5Pp5<Szzh17t{**`V&^y*R^GlofYJP9rbOCHHAwTvTGBiBf"
            b"_71%=gx(NHX%cE626#>kgClDAZ6++Of1lL<ZKn1&fW7oZFWxMW2R@x&Hjmn0c$q7HUaXX3OZ@)Dd4m!1W-()(?%%hX"
            b")&A71V)FU**D#umH4XzQ&t}c|(i^;7xx7f456$t;YHw)xLU@DF*nZd|E8eVic_1Z+^Q_)teilYVK98~No$=?l;}a}H"
            b"+B_3J+Z`YO&O+{$Ja5s)W@TsgMYBehKSI46%9(XHd&F(Kg8x61stW)"
        )
    )
    data = (int.from_bytes(raw[i : i + 6], "little") for i in range(0, len(raw), 6))

    selected = 0

    def check_row(mode, m, k, cuts, row):
        make = set_B if mode else make_B
        apply = addon if mode == 2 else check_code

        def rec(box, d, gs):
            nonlocal selected
            gs = [g for g in gs if reaches(row[g] - k, box)]
            if not gs:
                return
            token = next(data)
            cls = token & 3
            selected = token >> 16
            if cls:
                B = make(k, box, cuts, cls, gs)
                if B is None or not B.valid:
                    return
                gs = tailcap(B, gs)
                if not gs:
                    return
                for j in range(13):
                    if (token >> (j + 2)) & 1:
                        gs = apply(B, gs, m, k, d, j)
                        if not gs:
                            return
            if d >= 23:
                raise ArithmeticError(("unresolved path", mode, m, k, box))
            for child in children(box):
                rec(child, d + 1, gs)

        rec(start, 0, list(row))

    for (mode, m, k, cuts), row in sorted(collect12().items()):
        if debug:
            import time

            start_time = time.process_time()
        check_row(mode, m, k, cuts, row)
        if debug:
            print(
                "path12",
                mode,
                m,
                k,
                len(row),
                round(time.process_time() - start_time, 2),
                flush=True,
            )
    if next(data, None) is not None:
        raise ArithmeticError("unused path instructions")


def verify_fourteen():
    """Reshetov's Appendix A support points. All operations are rational."""
    from fractions import Fraction as Q
    from itertools import combinations

    normals = [
        (19, 70, -410),
        (0, 289, -186),
        (-26, -389, -2),
        (-6, 207, -331),
        (13, -329, 101),
        (1, -167, 233),
        (-5, -263, 181),
        (0, -73, 253),
        (-27, -85, -443),
        (0, 107, 201),
        (0, 181, 103),
        (0, 287, -27),
        (32, -394, -134),
        (0, 18, 244),
    ]

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    def cross(a, b):
        return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))

    def mix(v, w):
        return tuple(sum(c * p[i] for c, p in zip(w, v)) for i in range(3))

    def average(v):
        return mix(v, [Q(1, len(v))] * len(v))

    def require(test):
        if not test:
            raise ArithmeticError("failed upper witness")

    def det(a, b, c):
        return dot(cross(a, b), c)

    def bounds(a, b, c, d):
        coeff = (det(b, c, d), -det(a, c, d), det(a, b, d), -det(a, b, c))
        return min(coeff) > 0 or max(coeff) < 0

    require(any(bounds(*s) for s in combinations(normals, 4)))
    rhs = [dot(n, n) for n in normals]
    vertices = {}
    for i, j, k in combinations(range(len(normals)), 3):
        a, b, c = normals[i], normals[j], normals[k]
        d = det(a, b, c)
        if not d:
            continue
        v = mix(
            [cross(b, c), cross(c, a), cross(a, b)], [Q(rhs[r], d) for r in (i, j, k)]
        )
        slacks = [r - dot(n, v) for n, r in zip(normals, rhs)]
        if min(slacks) < 0:
            continue
        active = frozenset(r for r, s in enumerate(slacks) if s == 0)
        require(len(active) == 3)
        vertices[v] = active
    require(len(vertices) == 24)
    faces = [[p for p, t in vertices.items() if j in t] for j in range(len(normals))]
    volume = 0
    terms = []
    for face in faces:
        require(len(face) >= 3)
        center = average(face)
        degree = dict.fromkeys(face, 0)
        for p, q in combinations(face, 2):
            if len(vertices[p] & vertices[q]) != 2:
                continue
            degree[p] += 1
            degree[q] += 1
            d = abs(det(center, p, q))
            require(d > 0)
            volume += d
            terms.append((d, mix([center, p, q], [1, 1, 1])))
        require(set(degree.values()) == {2})
    G = mix([z for d, z in terms], [d / (4 * volume) for d, z in terms])
    require(all(isinstance(x, Q) for x in G))
    stable = []
    for i, (n, r) in enumerate(zip(normals, rhs)):
        h = r - dot(G, n)
        require(h > 0)
        f = mix([G, n], [1, h / r])
        require(dot(f, n) == r)
        least = min(
            t - dot(f, m) for j, (m, t) in enumerate(zip(normals, rhs)) if i != j
        )
        require(least != 0)
        if least > 0:
            stable.append(i + 1)
    require(len(stable) == 1)
    print("Reshetov witness passed. Stable face (one-based)", stable[0])


def short12(parent):
    return (
        covered_arms(parent)
        or covered11(parent)
        or covered12(parent)
        or covered8(parent)
        or covereddual(parent)
    )


if __name__ == "__main__":
    verify_fourteen()
    verify_arms()
    verify11()
    print(
        "Verified arm classes through 11", len(ARM_DATA) + len(DATA11) + len(SINGLE11)
    )
    verify_paths(lambda p: covered_arms(p) or covered11(p))
    print("Every tree excluded through eleven faces")
    verify12()
    verify_cut12()
    verify8()
    print("Verified outer regions for the twelve-face arm tests")
    checkdual()
    print("Verified central regions for all three long arm pairs")
    verify_paths12(short12)
    print("Every tree excluded through twelve faces")
    print('{"interval": ["13", "14"]}')
