"""Certified enclosure for spin-two-heisenberg-chain-haldane-gap (https://lefttosolve.com/physics/p/spin-two-heisenberg-chain-haldane-gap).

Prints {"interval": ["0", "<b>"]} on its last line, where b is a rigorous upper bound on
Delta = liminf_{L even} (E_1(L) - E_0(L)) for the spin-2 Heisenberg ring H_L = sum_i S_i.S_{i+1}.
The lower end 0 is trivial. The method and its error analysis are in README.md; in short:

  (1) Lieb-Mattis: psi0 is a unique singlet, so for O = sum_j f_j S^+_j (f supported on w sites)
      Delta(L) <= <O^+ (H-E0) O>/<O^+ O> = t*N_f/<Q_f>,   t = -E0(L)/L,  Q_f = (sum_j f_j S_j)^2,
      N_f = sum over ring bonds of (f_i - f_{i+1})^2   (exact double-commutator sum rule).
  (2) Window certificate: K = (6 sum f_j^2 - m) 1 + sum_{i<j} c_ij S_i.S_j is positive semidefinite on (C^5)^{(x)w},
      where for every distance r >= 2 the couplings c_{i,i+r} add up to those of Q_f (sum_i 2 f_i f_{i+r}), and
      nu_i = c_{i,i+1} - 2 f_i f_{i+1}. Translation invariance (<S_i.S_{i+r}> independent of i, = -t for r = 1) gives
      <K> = <Q_f> - m - t*sum(nu) >= 0, hence Delta(L) <= g(t) := t*N_f/(m + t*sum(nu)). K >= 0 is verified
      rigorously below (part 2).
  (3) t is bounded: t <= 6 (|S_i.S_j| <= 6), and for all large even L, t >= -e_MPS - eps, where e_MPS is the
      exact energy per bond of an explicit translation-invariant matrix product state (2-site cell, D=8)
      in the limit L -> infinity, enclosed rigorously below (part 1). g is monotone, so
      liminf Delta(L) <= max(g(t_star), g(6)) with t_star = -(upper end of the e_MPS enclosure).

Everything is exact rational arithmetic except the positive-definiteness test of part 2, which uses
floating point with a rigorous a-posteriori error bound (no trust in floating point results).
"""
import json, math, sys, time
from fractions import Fraction as Fr
import numpy as np

T0 = time.time()
def require(cond, msg):
    if not cond:
        print('FAILED: ' + msg, file=sys.stderr); sys.exit(1)
def log(*a):
    print('[%6.1fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)

# ============================================================== data (filled in by the generator)
MPS_P = 1048576
MPS_A = [[[347, 4212, 31247, 0, -174, -187761, 3064, 27757], [2508, 27600, 172828, 338, 3351, -630593, -17569, -44224], [-9069, -84240, -373886, -2732, -29729, 0, 186059, 701249], [0, -60, -993, 0, 0, 10910, -62, -1169], [14, -451, -8213, 0, -55, 74112, 419, -916], [14268, 80475, 0, 7857, 70244, 0, -290874, 0], [179, -1719, -37345, 34, -304, 222949, 6490, 46972], [-1029, 2754, 89596, -411, -423, 0, -29902, -309974]], [[4927, 44549, 217368, 0, -2464, -626616, 32407, 193089], [26527, 191999, 576780, 4794, 35441, 177699, -122217, -147589], [-63088, -281136, 105360, -28892, -206804, 0, 620935, -197610], [0, -850, -10505, 0, 0, 75892, -887, -12362], [198, -4773, -57135, 0, -787, 247333, 4426, -6371], [47616, -22678, 0, 54656, 234425, 0, 81967, 0], [1888, -11958, -124630, 490, -3217, -62826, 45146, 156760], [-7160, 9192, -25248, -4344, -2944, 0, -99791, 87349]], [[42829, 254721, 591800, 0, -21415, 225394, 185297, 525699], [151673, 522731, -207468, 41673, 202644, -30665, -332744, 53088], [-171761, 101124, -18181, -165198, -563040, 0, -223350, 34100], [0, -7386, -60066, 0, 0, 206621, -7708, -70681], [1717, -27291, -155553, 0, -6838, -88966, 25308, -17346], [-17128, 3913, 0, 148805, -84322, 0, -14145, 0], [10794, -32556, 44830, 4255, -18392, 10842, 122914, -56387], [-19493, -3306, 4357, -24839, -8014, 0, 35895, -15073]], [[248194, 708149, -217368, 0, -124101, -39420, 515144, -193089], [421666, -191999, 36285, 241494, 563370, 3528, 122217, -9285], [63088, -17686, 2092, -459266, 206804, 0, 39063, -3923], [0, -42802, -166990, 0, 0, -75892, -44670, -196501], [9951, -75870, 57135, 0, -39628, 15560, 70360, 6371], [2996, -450, 0, -54656, 14748, 0, 1627, 0], [30009, 11958, -7840, 24658, -51132, -1247, -45146, 9862], [7160, 578, -501, -69055, 2944, 0, -6278, 1734]], [[880755, -212191, 31247, 0, -440393, 3727, -154359, 27757], [-126349, 27600, -3431, 856979, -168810, -249, -17569, 878], [-9069, 1672, -147, 137616, -29729, 0, -3694, 276], [0, -151891, 50037, 0, 0, 10910, -158518, 58880], [35313, 22734, -8213, 0, -140627, -1471, -21083, -916], [-283, 32, 0, 7857, -1394, 0, -115, 0], [-8992, -1719, 741, 87501, 15321, 88, 6490, -933], [-1029, -55, 35, 20692, -423, 0, 594, -122]]]          # A[s][a][b] integers; the MPS tensor is A/MPS_P ; s indexes m = 2,1,0,-1,-2
MPS_B = [[[-880758, 212349, 31302, 0, -441990, 3741, 154988, 27886], [126255, -27600, -3434, 859135, -169307, -249, 17629, 881], [-9053, 1671, 147, -137810, 29783, 0, -3702, -277], [0, -151519, -49969, 0, 0, -10916, -158664, -58978], [35187, 22668, 8198, 0, 140636, 1472, -21100, 916], [-282, 32, 0, -7852, 1394, 0, -115, 0], [8956, 1713, 740, 87431, 15310, 88, -6490, -933], [-1024, -54, -35, -20659, 423, 0, 593, 122]], [[248195, 708674, 217749, 0, 124551, 39563, 517243, 193989], [421352, -191998, -36321, -242101, -565029, -3538, 122637, 9322], [-62976, 17668, 2092, -459916, 207184, 0, -39153, -3934], [0, 42698, -166761, 0, 0, -75939, 44711, -196827], [-9916, 75652, 57032, 0, -39631, 15562, -70418, 6372], [-2985, 449, 0, -54622, 14745, 0, -1628, 0], [29889, 11917, 7823, -24638, 51095, 1247, -45148, -9869], [-7127, -576, -500, -68946, 2943, 0, 6274, 1734]], [[-42830, -254910, 592839, 0, -21493, 226208, -186052, 528149], [-151560, -522728, -207676, 41778, 203241, -30752, 333888, 53302], [-171456, 101020, 18181, 165432, 564075, 0, -223865, -34200], [0, -7368, 59984, 0, 0, -206751, -7716, 70798], [1711, -27212, 155274, 0, 6839, 88982, 25329, 17349], [-17065, 3902, 0, -148711, 84307, 0, -14148, 0], [-10751, 32446, 44727, 4252, -18379, 10839, -122919, -56425], [-19403, -3293, -4344, 24800, 8013, 0, 35872, 15073]], [[4927, 44582, -217749, 0, 2473, 628880, 32540, -193989], [26507, 191998, -577360, -4806, -35546, -178209, -122637, 148185], [62976, 280844, 105357, -28933, -207184, 0, -622365, -198185], [0, 848, -10491, 0, 0, 75939, 888, -12382], [-197, 4759, -57032, 0, -787, 247377, -4430, -6372], [-47442, 22611, 0, 54622, 234381, 0, -81987, 0], [1880, -11917, 124347, -489, 3214, 62810, 45148, -156868], [7127, -9155, -25174, -4337, -2943, 0, 99727, 87350]], [[-347, -4216, 31302, 0, -174, -188439, -3077, 27886], [-2506, -27600, 173002, 339, 3361, -632402, 17629, -44402], [-9053, -84153, 373876, 2736, 29783, 0, 186487, -703290], [0, -60, 992, 0, 0, -10916, -63, 1171], [14, -450, 8198, 0, 55, -74125, 419, 916], [14216, 80239, 0, -7852, -70230, 0, -290944, 0], [-178, 1713, -37260, 34, -304, 222890, -6490, 47004], [-1024, 2743, -89334, 410, 423, 0, -29882, 309974]]]
CERT = {"w": 8, "f": ["2047/2048", "-1957/4096", "1969/2048", "-3183/4096", "3183/4096", "-1969/2048", "1957/4096", "-2047/2048"], "c": {"0-1": "111935397/4194304", "1-2": "247604203/4194304", "2-3": "334602817/4194304", "3-4": "753399775/8388608", "4-5": "334602817/4194304", "5-6": "247604203/4194304", "6-7": "111935397/4194304", "0-2": "4031055/2097152", "1-3": "6229131/8388608", "2-4": "6266303/4194304", "3-5": "6266303/4194304", "4-6": "6229131/8388608", "5-7": "4031055/2097152", "0-3": "-6515601/4194304", "1-4": "-6229131/8388608", "2-5": "-3876961/2097152", "3-6": "-6229131/8388608", "4-7": "-6515601/4194304", "0-4": "6515601/4194304", "1-5": "3853333/4194304", "2-6": "3853333/4194304", "3-7": "6515601/4194304", "0-5": "-4030543/2097152", "1-6": "-3829849/8388608", "2-7": "-4030543/2097152", "0-6": "4005979/4194304", "1-7": "4005979/4194304", "0-7": "-4190209/2097152"}, "m": "-3893745/2048"}            # window w, f_j, couplings c_ij ('i-j'), m: exact fraction strings

MS = [2, 1, 0, -1, -2]
SQRT6_LO, SQRT6_HI = Fr(2449489742783178, 10**15), Fr(2449489742783179, 10**15)
require(SQRT6_LO**2 < 6 < SQRT6_HI**2, 'check failed: SQRT6_LO**2 < 6 < SQRT6_HI**2')

# ============================================================== exact interval helper (Fraction endpoints)
class Iv:
    def __init__(self, lo, hi=None):
        self.lo = Fr(lo); self.hi = Fr(lo if hi is None else hi); require(self.lo <= self.hi, 'empty interval')
    def __add__(s, o): o = o if isinstance(o, Iv) else Iv(o); return Iv(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return Iv(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-(o if isinstance(o, Iv) else Iv(o)))
    def __mul__(s, o):
        o = o if isinstance(o, Iv) else Iv(o)
        p = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]; return Iv(min(p), max(p))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = o if isinstance(o, Iv) else Iv(o)
        require(o.lo > 0 or o.hi < 0, 'division by an interval containing 0')
        return s * Iv(min(1 / o.lo, 1 / o.hi), max(1 / o.lo, 1 / o.hi))
    def __repr__(s): return '[%.15g, %.15g]' % (s.lo, s.hi)

def h_terms():
    """Two-site spin-2 Heisenberg bond h = S.S = SzSz + (S+S- + S-S+)/2 in the basis |m1 m2>, m in MS.
    Returns {(s,t,u,v): (q, k)} meaning <st|h|uv> = q*sqrt(k) with q rational, k in {1, 6}."""
    out = {}
    for u, mu in enumerate(MS):
        for v, mv in enumerate(MS):
            out[(u, v, u, v)] = (Fr(mu * mv), 1)
            for du in (1, -1):
                mu2, mv2 = mu + du, mv - du
                if abs(mu2) <= 2 and abs(mv2) <= 2:
                    a = (2 - mu) * (3 + mu) if du == 1 else (2 + mu) * (3 - mu)   # |<mu2|S^{+-}|mu>|^2
                    b = (2 + mv) * (3 - mv) if du == 1 else (2 - mv) * (3 + mv)   # |<mv2|S^{-+}|mv>|^2
                    ab = a * b; r = math.isqrt(ab)
                    if r * r == ab: val = (Fr(r, 2), 1)
                    else:
                        require(ab % 6 == 0 and math.isqrt(ab // 6) ** 2 == ab // 6, 'check failed: ab % 6 == 0 and math.isqrt(ab // 6) ** 2 == ab // 6')
                        val = (Fr(math.isqrt(ab // 6), 2), 6)
                    out[(MS.index(mu2), MS.index(mv2), u, v)] = val
    return out

# ============================================================== part 1: e_MPS (rigorous)
def objmat(rows): return np.array(rows, dtype=object)
def kron(X, Y):
    n1, m1 = X.shape; n2, m2 = Y.shape
    out = np.empty((n1 * n2, m1 * m2), dtype=object)
    for i in range(n1):
        for j in range(m1):
            out[i * n2:(i + 1) * n2, j * m2:(j + 1) * m2] = X[i, j] * Y
    return out
def absm(M): return np.vectorize(abs, otypes=[object])(M)

def krawczyk(T, lam_f, x_f, k):
    """T: exact square matrix (Fractions). (lam_f, x_f): float approximation of an eigenpair, x_f[k] != 0.
    Proves: there is an eigenpair (lam, x) of T with x[k] = x_t[k], |lam - lam_t| <= rho, |x - x_t|_inf <= rho.
    Unknown y (y_i = x_i - x_t[i] for i != k, y_k = lam - lam_t) solves F(y) = r + J y - y_k P y = 0 with
    r = (T - lam_t) x_t, J = (T - lam_t) with column k replaced by -x_t, P = identity with (k,k) entry 0.
    g(y) = y - R F(y) maps the box |y_i| <= rho into itself if |R r| + rho |I - RJ| 1 + rho^2 |R| 1 <= rho, and is a
    contraction there if ||I - RJ||_inf + 2 rho ||R||_inf < 1 (then R is invertible and the fixed point is a zero
    of F).  All quantities are exact rationals."""
    n = T.shape[0]
    lam_t = Fr(lam_f); x_t = np.array([Fr(v) for v in x_f], dtype=object)
    J = T.copy()
    for i in range(n): J[i, i] -= lam_t
    r = J.dot(x_t)
    J[:, k] = -x_t
    R = np.linalg.inv(np.array(J, dtype=float))
    Rq = objmat([[Fr(v) for v in row] for row in R])
    C = np.identity(n, dtype=object) * Fr(1) - Rq.dot(J)
    ones = np.array([Fr(1)] * n, dtype=object)
    Cabs = absm(C).dot(ones); Rabs = absm(Rq).dot(ones); Rr = absm(Rq.dot(r))
    normC, normR = max(Cabs), max(Rabs)
    require(normC < 1, 'Krawczyk: ||I - RJ|| >= 1')
    rho = Fr(float(max(Rr) * 2 / (1 - normC)) * 1.01)
    require(all(Rr[i] + rho * Cabs[i] + rho * rho * Rabs[i] <= rho for i in range(n)), 'Krawczyk inclusion failed')
    require(normC + 2 * rho * normR < 1, 'Krawczyk contraction failed')
    return lam_t, x_t, rho

def ldl_pd(M):
    """exact test that the symmetric rational matrix M is positive definite (all LDL^T pivots > 0)"""
    M = [[Fr(x) for x in row] for row in M]; n = len(M)
    for k in range(n):
        if M[k][k] <= 0: return False
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            for j in range(k, n): M[i][j] -= f * M[k][j]
    return True

def part1():
    A = objmat(MPS_A); B = objmat(MPS_B)
    d, D = A.shape[0], A.shape[1]; n = D * D
    P = MPS_P
    # (a) primitivity of the cell map Phi(X) = sum_{s,t} (A^s B^t) X (A^s B^t)^T :
    #     the products of two cells span all D x D matrices (rank D^2 modulo a prime implies rank D^2 over Q)
    p = (1 << 61) - 1
    K = [A[s].dot(B[t]) for s in range(d) for t in range(d)]
    rows = [[int(x) % p for x in k1.dot(k2).reshape(-1)] for k1 in K for k2 in K]
    rank = 0
    for c in range(n):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][c], p - 2, p); rows[rank] = [(x * inv) % p for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][c]:
                f = rows[i][c]; rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rank])]
        rank += 1
    require(rank == n, 'MPS cell map not primitive')
    log('part 1: span of two-cell products has full rank', rank, '-> transfer map primitive')
    # (b) exact transfer matrices, scaled to the true tensors A/P, B/P
    EA = sum(kron(A[s], A[s]) for s in range(d)); EB = sum(kron(B[s], B[s]) for s in range(d))
    T = EA.dot(EB)
    scale = lambda M, e: np.vectorize(lambda x: Fr(int(x), P ** e), otypes=[object])(M)
    Tq, EAq, EBq = scale(T, 4), scale(EA, 2), scale(EB, 2)
    hterms = h_terms()
    def bondop(X, Y):     # sum h_{st,uv} (X^s Y^t) (x) (X^u Y^v), split as rational part + sqrt6 part
        prod = {(s, t): X[s].dot(Y[t]) for s in range(d) for t in range(d)}
        Mr = np.zeros((n, n), dtype=object) * Fr(0); M6 = np.zeros((n, n), dtype=object) * Fr(0)
        for (s, t, u, v), (q, kk) in hterms.items():
            term = kron(prod[(s, t)], prod[(u, v)])
            if kk == 1: Mr = Mr + q * term
            else: M6 = M6 + q * term
        return scale(Mr, 4), scale(M6, 4)
    XABr, XAB6 = bondop(A, B); XBAr, XBA6 = bondop(B, A)
    Ybr = EAq.dot(XBAr).dot(EBq); Yb6 = EAq.dot(XBA6).dot(EBq)
    log('part 1: exact transfer and bond matrices built')
    # (c) verified Perron eigenpairs (right and left), normalised at the diagonal index 0
    Tf = np.array(Tq, dtype=float)
    def approx(Mf):
        ev, V = np.linalg.eig(Mf); i = int(np.argmax(abs(ev))); x = V[:, i].real
        X = x.reshape(D, D); X = (X + X.T) / 2; x = X.reshape(-1); return ev[i].real, x / x[0]
    lam_r, xr = approx(Tf); lam_l, xl = approx(Tf.T)
    lam, r, rho_r = krawczyk(Tq, lam_r, xr, 0)
    lam2, l, rho_l = krawczyk(Tq.T.copy(), lam_l, xl, 0)
    log('part 1: Krawczyk ok, rho_r = %.3g, rho_l = %.3g' % (rho_r, rho_l))
    # (d) the enclosed eigenvectors are positive definite matrices, hence the Perron vectors of the primitive map
    for v, rho in ((r, rho_r), (l, rho_l)):
        X = v.reshape(D, D); require(all(X[i, j] == X[j, i] for i in range(D) for j in range(D)), 'eigenvector approximation not symmetric')
        Xs = [[X[i, j] - (D * rho if i == j else 0) for j in range(D)] for i in range(D)]
        require(ldl_pd(Xs), 'eigenvector not positive definite')
    # the eigenvalue enclosures must then be the same Perron root; intersect them
    lam_iv = Iv(max(lam - rho_r, lam2 - rho_l), min(lam + rho_r, lam2 + rho_l))
    # (e) e_MPS = (1/2) [ l^T X_AB r / lam + l^T E_A X_BA E_B r / lam^2 ] / (l^T r)
    ones = np.array([Fr(1)] * n, dtype=object)
    def bil(M):
        c = l.dot(M).dot(r)
        err = absm(l).dot(absm(M)).dot(ones) * rho_r + ones.dot(absm(M)).dot(absm(r)) * rho_l \
            + ones.dot(absm(M)).dot(ones) * rho_l * rho_r
        return Iv(c - err, c + err)
    s6 = Iv(SQRT6_LO, SQRT6_HI)
    num1 = bil(XABr) + s6 * bil(XAB6)
    num2 = bil(Ybr) + s6 * bil(Yb6)
    den = bil(np.identity(n, dtype=object) * Fr(1))
    e = (num1 / lam_iv + num2 / (lam_iv * lam_iv)) / (den * 2)
    log('part 1: e_MPS in', e)
    return e

# ============================================================== part 2: window certificate K >= 0
WEIGHT = {2: 1, 1: 1, 0: 6, -1: 1, -2: 1}   # diagonal congruence D = prod sqrt(weight) makes K' = D K D rational

def part2():
    w = CERT['w']; f = [Fr(x) for x in CERT['f']]; m = Fr(CERT['m'])
    c = {}
    for key, v in CERT['c'].items():
        i, j = map(int, key.split('-')); require(0 <= i < j < w, 'bad pair'); v = Fr(v)
        if v: c[(i, j)] = v
    require(len(f) == w, 'f has the wrong length')
    # K = (6 sum f^2 - m) 1 + sum_{i<j} c_ij S_i.S_j. Translation invariance: <S_i.S_{i+r}> = C(r) for every i, so the
    # couplings at distance r >= 2 may be redistributed as long as their sum is that of Q_f; at distance 1 the excess
    # nu_i = c_{i,i+1} - 2 f_i f_{i+1} multiplies <S_i.S_{i+1}> = -t.  Then <K> = <Q_f> - m - t * sum(nu).
    for r in range(2, w):
        require(sum(c.get((i, i + r), 0) for i in range(w - r)) == sum(2 * f[i] * f[i + r] for i in range(w - r)),
                'distance-%d couplings do not add up to those of Q_f' % r)
    nu = [c.get((i, i + 1), 0) - 2 * f[i] * f[i + 1] for i in range(w - 1)]
    c0 = 6 * sum(x * x for x in f) - m
    lcm = 1
    for v in list(c.values()) + [c0]: lcm = lcm * v.denominator // math.gcd(lcm, v.denominator)
    cI = {k: int(v * lcm) for k, v in c.items()}; c0I = int(c0 * lcm)          # exact integers: den*K' = 2*lcm*K'
    # configurations (digits 0..4 <-> m = 2..-2) with total S^z = 0; K is SU(2)-invariant, so its spectrum is that of
    # this sector (every multiplet of integer spin has an M = 0 vector)
    allc = np.indices((5,) * w).reshape(w, -1).T.astype(np.int64)
    mval = 2 - allc
    conf = allc[mval.sum(axis=1) == 0]; mv = 2 - conf
    pw = 5 ** np.arange(w - 1, -1, -1, dtype=np.int64)
    code = conf @ pw                                    # sorted increasing, since allc is in lexicographic order
    require(bool(np.all(np.diff(code) > 0)), 'codes not sorted')
    nconf = len(code)
    wt = np.prod(np.where(mv == 0, 6, 1), axis=1).astype(np.int64)
    LIM = 2 ** 62
    # exact sparse entries of 2*lcm*K' (row, col, value)
    rows = [np.arange(nconf)]; cols = [np.arange(nconf)]
    diag = np.full(nconf, 2 * c0I, dtype=object)
    vals = []
    for (i, j), v in cI.items():
        diag = diag + 2 * v * (mv[:, i] * mv[:, j]).astype(object)
    vals.append(np.array([int(x) * int(y) for x, y in zip(diag, wt)], dtype=object))
    for (i, j), v in cI.items():
        for du in (1, -1):
            ok = (np.abs(mv[:, i] + du) <= 2) & (np.abs(mv[:, j] - du) <= 2)
            k = np.nonzero(ok)[0]; mi = mv[k, i]; mj = mv[k, j]
            a = np.where(du == 1, (2 - mi) * (3 + mi), (2 + mi) * (3 - mi))
            b = np.where(du == 1, (2 + mj) * (3 - mj), (2 - mj) * (3 + mj))
            code2 = code[k] - du * pw[i] + du * pw[j]        # digit = 2 - m
            k2 = np.searchsorted(code, code2); require(bool(np.all(code[k2] == code2)), 'target configuration missing')
            sq = a * b * wt[k] * wt[k2]
            require(bool(np.all(sq < 2 ** 52)), 'square too large')
            rt = np.rint(np.sqrt(sq.astype(float))).astype(np.int64)
            require(bool(np.all(rt * rt == sq)), 'congruence entry not rational')
            require(abs(v) * int(rt.max()) < LIM // 64, 'entry too large')
            rows.append(k2); cols.append(k); vals.append(v * rt)  # (2 lcm) * c_ij * sqrt(ab W W')/2
    rows = np.concatenate(rows); cols = np.concatenate(cols)
    vals = np.concatenate([np.asarray(x, dtype=object) for x in vals])
    require(max(abs(int(x)) for x in vals) < LIM // 64, 'entry too large')
    vals = vals.astype(np.int64)
    # symmetry group: spin flip F always; reflection R when the couplings are reflection invariant
    refl = all(c.get((w - 1 - j, w - 1 - i), 0) == v for (i, j), v in c.items())
    flipc = (4 - conf) @ pw; refc = conf[:, ::-1] @ pw; frc = (4 - conf[:, ::-1]) @ pw
    gcodes = [code, flipc] + ([refc, frc] if refl else [])
    glabs = [(1, 1), (-1, 1)] + ([(1, -1), (-1, -1)] if refl else [])
    chars = glabs
    repc = np.min(np.stack(gcodes), axis=0)              # orbit representative = smallest code in the orbit
    orb_codes, orb = np.unique(repc, return_inverse=True)
    repidx = np.searchsorted(code, orb_codes)
    log('part 2: window w=%d, %d configurations, %d orbits, reflection symmetry: %s, %d entries'
        % (w, nconf, len(orb_codes), refl, len(vals)))
    worst = None
    for ch in chars:
        # a(x) = sum over group elements g with g(rep(x)) = x of chi(g)
        a = np.zeros(nconf, dtype=np.int64)
        for gc, lab in zip(gcodes, glabs):
            chi = (ch[0] if lab[0] == -1 else 1) * (ch[1] if lab[1] == -1 else 1)
            img = gc[repidx[orb]]                         # code of g(rep(x))
            a += chi * (img == code)
        keep = np.unique(orb[a != 0])
        pos = np.full(len(orb_codes), -1, dtype=np.int64); pos[keep] = np.arange(len(keep))
        sel = (a[rows] != 0) & (a[cols] != 0)
        pr, pc = pos[orb[rows[sel]]], pos[orb[cols[sel]]]
        wv = a[rows[sel]] * a[cols[sel]] * vals[sel]          # |a| <= 4: no overflow (checked bounds above)
        nb = len(keep); key = pr * nb + pc
        order = np.argsort(key, kind='stable'); key = key[order]; wv = wv[order]
        ukey, start = np.unique(key, return_index=True)
        maxdup = int(np.max(np.diff(np.append(start, len(key)))))
        # exact sums: split every term as hi * 2^32 + lo (0 <= lo < 2^32), add the parts in int64, recombine as
        # Python integers; |wv| < 2^62 and maxdup < 2^29 rule out any int64 overflow
        require(int(np.abs(vals).max()) * 16 < 2 ** 62 and maxdup < 2 ** 29, 'int64 sums could overflow')
        hi = np.add.reduceat(wv >> 32, start); lo = np.add.reduceat(wv & 0xFFFFFFFF, start)
        sums = [int(h) * 2 ** 32 + int(l) for h, l in zip(hi, lo)]
        M = np.zeros(nb * nb); M[ukey] = [float(x) for x in sums]   # float(int) is correctly rounded
        M = M.reshape(nb, nb)
        del key, wv, order, ukey, start, sums
        require(bool(np.array_equal(M, M.T)), 'block not symmetric')
        lb = pd_lower_bound(M)
        del M
        log('part 2: character %s block %d x %d: certified lambda_min >= %.4g (Jacobi-scaled units)' % (ch, nb, nb, lb))
        worst = lb if worst is None else min(worst, lb)
    require(worst > 0, 'window operator not certified positive definite')
    sigma = sum(nu)
    Nf = f[0] ** 2 + f[-1] ** 2 + sum((f[i] - f[i + 1]) ** 2 for i in range(w - 1))
    return m, sigma, Nf

def pd_lower_bound(M, shift=None):
    """M: float matrix, the entrywise correctly rounded value of an exact symmetric integer matrix M_ex
    (|M_ex - M| <= u|M|, u = 2^-53). Returns a positive number only if M_ex is positive definite. M is overwritten.
    1. Jacobi scaling, in place: A = fl(S M S), S = diag(fl(M_ii^-1/2)) (any float vector). Then A = S M_ex S + E1,
       |E1| <= 4u|A| (three roundings per entry).
    2. A <- fl(A - c I) (c = shift) and an in-place blocked Cholesky (below). If it runs to completion with the factor R,
       then R^T R = A + E2 with |E2| <= gamma_{n+1} |R^T||R| (Higham, Accuracy and Stability of Numerical Algorithms,
       Thm 10.3; its proof only uses that the algorithm ran to completion, with the inner sums evaluated in any order,
       cf. Rump, BIT 46 (2006) 433, Lemma 2.1). ||E2||_2 <= gamma_{n+1} ||R||_F^2 and ||R||_F^2 = tr(A + E2) gives
       ||E2||_2 <= gamma_{n+1} tr(A)/(1 - gamma_{n+1}).
    3. So lambda_min(S M_ex S) >= c - ||E2|| - ||E1|| - (rounding of the shift) >= c - gamma tr(A)/(1-gamma) - 5u n max|A|,
       and if this is positive, M_ex is positive definite (congruence with the invertible S)."""
    n = M.shape[0]; u = 2.0 ** -53
    require(n * u < 1e-9, 'matrix too large for the error bound')
    d = np.diag(M).copy(); require(bool((d > 0).all()), 'nonpositive diagonal entry')
    S = 1 / np.sqrt(d)
    M *= S[:, None]; M *= S[None, :]
    maxabs = max(float(M.max()), -float(M.min()))
    c = 5e-6 if shift is None else shift
    M.flat[::n + 1] -= c
    tr = float(np.trace(M))
    require(tr > 0, 'trace not positive')
    if not cholesky_inplace(M):
        return -1.0
    gam = 1.01 * (n + 1) * u
    bound = c - 1.01 * gam * tr * (1 + 2 * gam) / (1 - gam) - 5.1 * u * n * maxabs * 1.01 - 2 * u * (maxabs + c)
    return bound

def cholesky_inplace(A, bs=256, strip=2048):
    """Upper Cholesky factor R (A = R^T R) of the symmetric matrix A, computed in place in the upper triangle of A (only
    the upper triangle of A is used); right-looking and blocked, by contiguous rows. Every entry
    r_ij = (a_ij - sum_{k<i} r_ki r_kj) / r_ii and r_ii = sqrt(a_ii - sum_{k<i} r_ki^2) is computed with its inner sum
    split into partial sums (matrix products) evaluated in some order. Returns False if a pivot is not positive."""
    n = A.shape[0]
    for k0 in range(0, n, bs):
        k1 = min(k0 + bs, n)
        for j in range(k0, k1):
            if j > k0:
                A[j, j:] -= A[k0:j, j] @ A[k0:j, j:]
            p = A[j, j]
            if not p > 0: return False
            A[j, j] = math.sqrt(p)
            A[j, j + 1:] /= A[j, j]
        if k1 < n:
            for s0 in range(k1, n, strip):
                s1 = min(s0 + strip, n)
                A[s0:s1, s0:] -= A[k0:k1, s0:s1].T @ A[k0:k1, s0:]
    return True

# ============================================================== part 3: assemble
def main():
    e = part1()
    t_star = -e.hi
    require(t_star > 0, 'check failed: t_star > 0')
    m, sigma, Nf = part2()
    def g(t):
        dnm = m + sigma * t
        require(dnm > 0, 'certificate denominator not positive')
        return t * Nf / dnm
    b = max(g(t_star), g(Fr(6)))
    log('part 3: t_star = %.12f, g(t_star) = %.12f, g(6) = %.12f' % (t_star, g(t_star), g(Fr(6))))
    hi = Fr(math.ceil(b * 10 ** 6), 10 ** 6)
    require(hi >= b, 'check failed: hi >= b')
    print(json.dumps({"interval": ["0", "%d/%d" % (hi.numerator, hi.denominator)]}))

if __name__ == '__main__':
    main()
