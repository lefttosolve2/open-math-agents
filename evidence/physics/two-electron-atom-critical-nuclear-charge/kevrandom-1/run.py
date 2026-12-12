#!/usr/bin/env python3
"""Certified upper bound Z_c <= 91105/100000 for the two-electron atom.

H_Z = -1/2 D_1 - 1/2 D_2 - Z/r_1 - Z/r_2 + 1/r_12, Z_c = inf{Z>0 : inf sigma(H_Z) < -Z^2/2}.

Method (variational principle). For the explicit trial function below the Rayleigh
quotient E = <psi|H_Z|psi>/<psi|psi> is an upper bound on inf sigma(H_Z). This program
evaluates E at Z = 91105/100000 = 18221/20000 in EXACT rational arithmetic and asserts
E < -Z^2/2. By the HVZ theorem the essential spectrum starts at -Z^2/2, so such an E
proves a bound state below threshold at this Z, i.e. Z_c <= Z. The lower end 1/2 is
Lieb's bound N < 2Z+1 (a two-electron bound state needs Z > 1/2). No floating point
is used anywhere in the verification: every coefficient, integral and comparison is
a Fraction. (The coefficients were originally found by a floating-point eigensolve,
but they are used here only as an explicit list of rationals; rounding them to the
12 significant digits shown does not affect the asserted strict inequality, which
is rechecked exactly below.)

Trial function (Hylleraas form, symmetric under electron exchange):
  psi = sum_{(i,j,k) in BASIS} c_ijk * (r1^i r2^j + [i!=j] r1^j r2^i) * r12^k
        * exp(-ALPHA*(r1+r2)),   ALPHA = 2/5,  i+j+k <= 12, j <= i.

Matrix elements. With d^3x d^3y = 8*pi^2 * r1 r2 r12 dr1 dr2 dr12 over the triangle
|r1-r2| <= r12 <= r1+r2 (the common factor 8*pi^2 cancels in E), everything reduces to
  J(p,q,r) = int_triangle r1^(p+1) r2^(q+1) r12^(r+1) exp(-2*ALPHA*(r1+r2)) dr1 dr2 dr12
for integers p,q,r >= -1. J is evaluated by the closed form in j_integral():
integrate r12 first, expand (r1+r2)^(r+2) (binomial; factorials) and |r1-r2|^(r+2)
over the two half-planes r1>r2 and r2>r1 (the auxiliary tr() below: for fixed r2,
int_{r2}^inf r1^A e^{-a r1} dr1 = e^{-a r2} sum_s A!/(A-s)! r2^s/a^(s+1), then
int_0^inf t^m e^{-2 a t} dt = m!/(2a)^(m+1)).

Kinetic energy. For an S-state factor F(r1,r2,r12) (times the exponential),
  D_1 F = F_11 + (2/r1) F_1 + F_33 + (2/r12) F_3
          + ((r1^2 + r12^2 - r2^2)/(r1 r12)) F_13,
  D_2 F = F_22 + (2/r2) F_2 + F_33 + (2/r12) F_3
          + ((r2^2 + r12^2 - r1^2)/(r2 r12)) F_23,
(subscripts denote partial derivatives; this is div-grad in the variables
r1, r2, r12 using grad_1 r1 = e1, grad_1 r12 = (x-y)/r12, e1.(x-y)/r12 =
(r1^2+r12^2-r2^2)/(2 r1 r12), and the analogue for electron 2). lap() implements
exactly these two formulas on monomials r1^p r2^q r12^r exp(-ALPHA*(r1+r2)),
including every cross shift. A pointwise cross-check of lap() against the
analytic monomial Laplacian was performed when this program was written.
"""
import json
from fractions import Fraction
from math import comb, factorial

F = Fraction
ALPHA = F(2, 5)
Z = F(18221, 20000)          # 0.91105, the charge at which binding is proved
OMEGA = 12
# Basis triples (i, j, k), generated in the order i=0..12, j=0..i,
# k=0..12-i-j. The coefficient c_ijk for each triple is COEFFS below (same order).
BASIS = [(i, j, k) for i in range(OMEGA + 1) for j in range(i + 1)
         for k in range(OMEGA - i - j + 1)]
COEFFS = [F(s) for s in (
    "3.46349537905e-01", "1.41800567651e-01", "-1.28619321350e-02",
    "1.28348983093e-03", "-7.05307117715e-05", "-4.76446377910e-06",
    "1.47352723413e-06", "-1.39465027706e-07", "7.08509339846e-09",
    "-2.04152259180e-10", "3.49660075446e-12", "-4.42786735423e-14",
    "1.40636912488e-16", "-1.57141935576e-01", "-4.52694946416e-02",
    "5.99221888408e-03", "-5.72161567632e-04", "4.54044032019e-05",
    "-2.93159347236e-06", "1.14714325947e-07", "-2.10328228305e-09",
    "-2.77600869722e-11", "1.30117067657e-12", "2.26121351669e-14",
    "1.99756914152e-16", "2.46353457949e-02", "2.11844484158e-02",
    "-2.70142451282e-03", "1.59706299716e-04", "-6.58592093197e-06",
    "1.78815705514e-07", "6.36440257394e-10", "1.07367464596e-10",
    "1.81699283068e-12", "-2.49061769315e-13", "-2.46019082888e-16",
    "7.13060492644e-02", "2.32040473823e-03", "-9.25499019077e-04",
    "9.36887693643e-05", "-6.82691312233e-06", "4.09245515663e-07",
    "-1.61276605190e-08", "2.92790160379e-10", "-3.72854093044e-12",
    "3.80614049142e-14", "-6.43766204368e-16", "-1.68179012953e-02",
    "-3.08114893465e-03", "4.75973583069e-04", "-2.55584804411e-05",
    "1.00385930854e-06", "-3.38794180630e-08", "3.29773923071e-10",
    "-5.46221377092e-12", "1.59528112383e-13", "9.28898393063e-16",
    "6.93094190891e-03", "5.34845189137e-04", "-8.22480570982e-05",
    "2.93598420150e-06", "-4.70306358887e-08", "3.52497474261e-09",
    "-1.78619853697e-11", "-1.14910487257e-12", "-6.76061443151e-15",
    "-1.46405303843e-02", "1.22685462822e-03", "7.46503058597e-06",
    "-4.10685273508e-06", "2.94602645038e-07", "-1.30351073832e-08",
    "6.43124440778e-10", "-7.98640396245e-12", "-4.84516393297e-14",
    "-3.49342949117e-17", "3.31078724581e-03", "5.89142310683e-05",
    "-2.96456718534e-05", "1.85365089843e-06", "-8.04748088715e-08",
    "8.20900224717e-10", "-3.15489331920e-11", "1.11123296441e-12",
    "5.26033157539e-15", "-1.21238010561e-03", "-2.58967721430e-05",
    "5.91163051430e-06", "-2.32399972999e-07", "2.77258381898e-09",
    "-6.70412946639e-11", "1.28593063826e-12", "8.29864514876e-15",
    "1.89552102713e-04", "-6.11912848598e-09", "-4.37049218435e-07",
    "3.39765167466e-08", "-3.28991381661e-10", "-4.78952354486e-12",
    "-1.12554315300e-13", "1.78542540716e-03", "-2.41554283639e-04",
    "8.53401164228e-06", "-2.39495983337e-07", "5.51436354289e-10",
    "2.49813381067e-10", "-5.22834588266e-12", "-8.34460509755e-14",
    "-4.42529889736e-16", "-3.37046375073e-04", "1.75477072051e-05",
    "-4.46619697145e-07", "2.02071532253e-08", "2.87129962181e-09",
    "-1.01917042125e-11", "-4.37941177802e-13", "-1.69224401314e-14",
    "1.21034218600e-04", "3.86372957018e-07", "-4.48188935222e-08",
    "-1.01118972747e-08", "2.94536505705e-11", "4.04428948553e-12",
    "3.97246707110e-14", "-1.66658385726e-05", "1.07177901959e-07",
    "-5.05345053265e-09", "-1.93412617364e-10", "3.69993494852e-12",
    "9.09349686324e-14", "1.23906349595e-06", "-9.36675059030e-09",
    "3.07959301395e-09", "-7.55868675188e-11", "-7.20712400412e-14",
    "-1.36936886689e-04", "2.05423544720e-05", "-5.88037525308e-07",
    "1.39915868684e-08", "-7.88773956770e-10", "-4.84995480592e-12",
    "3.39675446348e-13", "3.69351770186e-15", "1.62879677384e-05",
    "-1.17097781266e-06", "1.63318988240e-08", "1.91314615906e-09",
    "-1.85758226562e-11", "-1.80342290443e-12", "-2.06652224959e-14",
    "-7.07396887247e-06", "-1.58453267143e-07", "1.69734770529e-08",
    "-7.10736932340e-11", "1.02572797475e-13", "-6.63676029214e-14",
    "8.34444474435e-07", "1.03842775689e-08", "-2.22856422603e-09",
    "6.23710740391e-11", "-5.70035102761e-14", "-4.94536576314e-08",
    "-9.65769005603e-10", "1.39935744451e-11", "-3.52990834796e-14",
    "1.44462991157e-09", "9.30269966682e-11", "-3.22758698519e-12",
    "7.86302703518e-06", "-1.14341867650e-06", "3.51956137255e-08",
    "-6.51811757536e-10", "7.23058284059e-12", "3.15636287350e-13",
    "4.58309506942e-16", "-4.22002695156e-07", "9.58308237278e-08",
    "-9.36936268662e-09", "2.14320046392e-11", "4.16713115388e-13",
    "5.79638192431e-14", "3.16318573212e-07", "-2.72236890420e-09",
    "9.69122623560e-10", "-2.73248192743e-11", "-2.38347268265e-14",
    "-3.14723707284e-08", "1.39745960753e-09", "-3.48938102642e-11",
    "6.53362856233e-14", "1.53898778199e-09", "-6.42001977842e-11",
    "2.75759330847e-12", "-3.75528299767e-11", "5.40434390374e-13",
    "8.85802334540e-13", "-3.43846622755e-07", "2.88256596194e-08",
    "-3.94798961626e-11", "3.10551203407e-11", "-3.79556368284e-13",
    "-9.97231225554e-15", "-1.93935183548e-08", "2.11754109273e-09",
    "-9.16885072952e-11", "6.31606512772e-12", "1.37783848633e-14",
    "-5.94035534835e-09", "-1.16161509627e-09", "1.60704806278e-11",
    "2.29744429772e-14", "1.80772810936e-10", "3.61807288884e-11",
    "-1.50447654267e-12", "4.49948655955e-12", "-1.35464815155e-12",
    "-4.50586148918e-13", "1.66222092705e-08", "-9.94097832331e-10",
    "1.40490769040e-11", "-7.94472665804e-13", "-5.65174418622e-15",
    "1.60336477024e-11", "2.76892768093e-10", "-4.33554650979e-12",
    "-5.34056932799e-14", "4.37607637260e-10", "-3.74275054521e-14",
    "5.80482465619e-13", "-1.86835933637e-11", "1.05563801504e-12",
    "5.72909727845e-13", "-4.58056380866e-10", "-2.78086218047e-11",
    "-2.95578387670e-13", "1.93780834323e-14", "-1.14290770081e-10",
    "-3.12961098199e-12", "-1.15443769172e-13", "-1.32350621377e-12",
    "-5.97301604796e-13", "-2.74326564162e-13", "2.69179495663e-11",
    "1.33386406062e-12", "1.48534942628e-14", "2.03754871540e-12",
    "1.86489591952e-13", "1.83105627506e-13", "-7.55360930230e-13",
    "-3.42097532759e-14", "-6.77431315327e-14", "1.40551914202e-14",
)]


# --------------------------------------------------------------- J integrals
class JIntegral:
    """J(p,q,r) at exponent parameter a = 2*ALPHA, exact. See module docstring."""

    def __init__(self, a):
        self.a = a
        self.cache = {}
        self.tr_cache = {}

    def tr(self, A, B):
        # int_{r1>r2>0} r1^A r2^B exp(-a(r1+r2)) dr1 dr2, A,B >= 0 (elementary).
        if (A, B) not in self.tr_cache:
            a = self.a
            tot = F(0)
            for s in range(A + 1):
                coef = F(factorial(A), factorial(A - s)) / a ** (s + 1)
                m = B + A - s
                tot += coef * F(factorial(m)) / (2 * a) ** (m + 1)
            self.tr_cache[(A, B)] = tot
        return self.tr_cache[(A, B)]

    def __call__(self, p, q, r):
        if (p, q, r) not in self.cache:
            a = self.a
            P, Q, k = p + 1, q + 1, r + 2

            def od(n):  # int_0^inf t^n e^{-a t} dt
                return F(factorial(n)) / a ** (n + 1)

            s1 = sum(comb(k, j) * od(P + k - j) * od(Q + j) for j in range(k + 1))
            s2 = F(0)
            for m in range(k + 1):
                s2 += comb(k, m) * (-1) ** m * (
                    self.tr(k - m + P, m + Q) + self.tr(k - m + Q, m + P))
            self.cache[(p, q, r)] = (s1 - s2) / (r + 2)
        return self.cache[(p, q, r)]


# ------------------------------------------------------- monomial operator algebra
def _add(dst, src, scale=F(1)):
    for key, val in src.items():
        new = dst.get(key, F(0)) + scale * val
        if new:
            dst[key] = new
        elif key in dst:
            del dst[key]
    return dst


def _shift(t, dp, dq, dr, c=F(1)):
    out = {}
    for (p, q, r), v in t.items():
        key = (p + dp, q + dq, r + dr)
        out[key] = out.get(key, F(0)) + c * v
    return {k: v for k, v in out.items() if v}


def _diff(t, var, a):
    # d/d(variable var) of (monomial dict) * exp(-a*(r1+r2)); var 2 is r12,
    # which does not occur in the exponential, so no -a term there.
    out = {}
    for e, cc in t.items():
        if e[var] > 0:
            ne = list(e)
            ne[var] -= 1
            key = tuple(ne)
            out[key] = out.get(key, F(0)) + cc * e[var]
        if var in (0, 1):
            out[e] = out.get(e, F(0)) - cc * a
    return {k: v for k, v in out.items() if v}


def laplacian(t, which, a):
    """D_which on a monomial dict. which=1: shifts (1,0,-1), (-1,2,-1)*(-1),
    (-1,0,1) times F_13; which=2: shifts (0,1,-1), (2,-1,-1)*(-1), (0,-1,1)
    times F_23. These are the three pieces of each cross coefficient above."""
    o = 0 if which == 1 else 1
    out = {}
    _add(out, _diff(_diff(t, o, a), o, a))                       # F_oo
    if which == 1:
        _add(out, _shift(_diff(t, 0, a), -1, 0, 0, F(2)))       # (2/r1) F_1
    else:
        _add(out, _shift(_diff(t, 1, a), 0, -1, 0, F(2)))       # (2/r2) F_2
    _add(out, _diff(_diff(t, 2, a), 2, a))                       # F_33
    _add(out, _shift(_diff(t, 2, a), 0, 0, -1, F(2)))           # (2/r12) F_3
    cross = _diff(_diff(t, o, a), 2, a)
    if which == 1:
        _add(out, _shift(cross, 1, 0, -1))
        _add(out, _shift(cross, -1, 2, -1), F(-1))
        _add(out, _shift(cross, -1, 0, 1))
    else:
        _add(out, _shift(cross, 0, 1, -1))
        _add(out, _shift(cross, 2, -1, -1), F(-1))
        _add(out, _shift(cross, 0, -1, 1))
    return out


def apply_h(t, a, z):
    out = {}
    _add(out, laplacian(t, 1, a), F(-1, 2))
    _add(out, laplacian(t, 2, a), F(-1, 2))
    _add(out, _shift(t, -1, 0, 0), -z)
    _add(out, _shift(t, 0, -1, 0), -z)
    _add(out, _shift(t, 0, 0, -1), F(1))
    return out


def inner(d1, d2, J):
    tot = F(0)
    for (p, q, r), c1 in d1.items():
        for (p2, q2, r2), c2 in d2.items():
            tot += c1 * c2 * J(p + p2, q + q2, r + r2)
    return tot


def quotient():
    assert len(COEFFS) == len(BASIS)
    psi = {}
    for c, (i, j, k) in zip(COEFFS, BASIS):
        psi[(i, j, k)] = psi.get((i, j, k), F(0)) + c
        if i != j:
            psi[(j, i, k)] = psi.get((j, i, k), F(0)) + c
    psi = {key: val for key, val in psi.items() if val}
    J = JIntegral(2 * ALPHA)
    numerator = inner(psi, apply_h(psi, ALPHA, Z), J)
    denominator = inner(psi, psi, J)
    assert denominator > 0
    return numerator / denominator


E = quotient()
assert E < -Z * Z / 2, "variational energy is not below threshold"
print(json.dumps({"interval": ["1/2", str(Z)]}))
