"""Certified enclosure for two-electron-atom-critical-nuclear-charge.

https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge

Z_c = inf { Z > 0 : inf spec(H_Z) < -Z^2/2 },
H_Z = -1/2 D1 - 1/2 D2 - Z/r1 - Z/r2 + 1/r12   (atomic units).

The interval printed is [1/2, 99/100]:
  * a = 1/2 is Lieb's proven lower bound on Z_c;
  * b = 99/100 is a certified UPPER bound: the explicit 15-term trial function

        psi = sum_k c_k r1^{n_k} r2^{m_k} r12^{k_k} e^{-a_k r1 - b_k r2}

    has exact variational energy E(psi; Z=b) < -b^2/2, so H_b has a bound state below its
    ionisation threshold and hence Z_c <= b.

Every matrix element is a rational number computed with fractions.Fraction -- there is no
floating point anywhere in the certified path, so the inequality E < -b^2/2 is decided
exactly, not estimated.

Integrals (a, b > 0, P, Q >= 0), K(p, s) = p!/s^{p+1}, A(P, Q, a, b) = int_{r1>r2} r1^P r2^Q e:

    A(P, Q, a, b) = P! Q! / (a^{P+1} b^{Q+1})
                    - sum_{j=0}^{Q} (Q!/j!) (P+j)! / (b^{Q-j+1} (a+b)^{P+j+1})

    M(k, p, q) = int r1^p r2^q r12^k e   ((4 pi)^2-normalised: includes the r1^2 r2^2 measure)

using int f d^3r1 d^3r2 = 8 pi^2 int f r1 r2 r12 dr1 dr2 dr12 over the triangle
|r1-r2| <= r12 <= r1+r2.  For k >= 0, with n = k+2,

    M(k,p,q) = 1/(2n) [ sum_j C(n,j) K(p+1+j, a) K(q+1+n-j, b)
                       - sum_j C(n,j) (-1)^j ( A(p+1+n-j, q+1+j, a, b)
                                             + A(q+1+n-j, p+1+j, b, a) ) ]

and for k = -1 (int r1 r2 dr12 = 2 r1 r2 min(r1,r2)):

    M(-1,p,q) = A(p+1, q+2, a, b) + A(q+1, p+2, b, a).

Kinetic terms use the ket form
Delta_1 psi_j = psi_j [ a_j^2 - 2 a_j/r1 + k_j(k_j+1)/r12^2 - 2 k_j a_j r1/r12^2 ]
(symmetrically for Delta_2), and T = -1/4 (<i|Delta_1+Delta_2|j> + <j|Delta_1+Delta_2|i>).

The basis and coefficients were optimised in floating point and then rounded to small
rationals; the certified inequality is checked exactly in this script, so rounding can only
weaken the claim, never falsify it.  Expected run time: a few seconds.
"""
import json
from fractions import Fraction as F
from math import comb, factorial


def K(p, s):
    """int_0^inf r^p e^{-s r} dr, exact."""
    return F(factorial(p)) / s**(p+1)


def A(P, Q, a, b):
    """int_{r1 > r2} r1^P r2^Q e^{-a r1 - b r2} dr1 dr2, exact."""
    s = F(factorial(P) * factorial(Q)) / (a**(P+1) * b**(Q+1))
    for k in range(Q+1):
        s -= F(factorial(Q), factorial(k)) * F(factorial(P+k)) / (b**(Q-k+1) * (a+b)**(P+k+1))
    return s


def M(k, p, q, a, b):
    """int r1^p r2^q r12^k e, (4 pi)^2-normalised, exact."""
    if k == -1:
        return A(p+1, q+2, a, b) + A(q+1, p+2, b, a)
    n = k + 2
    plus = F(0)
    minus = F(0)
    for j in range(n+1):
        c = comb(n, j)
        plus += c * K(p+1+j, a) * K(q+1+n-j, b)
        minus += c * (-1)**j * (A(p+1+n-j, q+1+j, a, b) + A(q+1+n-j, p+1+j, b, a))
    return (plus - minus) / (2*n)


def Mt(c, k, p, q, a, b):
    if c == 0:
        return F(0)
    return c * M(k, p, q, a, b)


def lap(x, y):
    """<x|Delta_1 + Delta_2|y> for the ket y."""
    n1, m1, k1, a1, b1 = x
    n2, m2, k2, a2, b2 = y
    a, b, Kk, P, Q = a1+a2, b1+b2, k1+k2, n1+n2, m1+m2
    d1 = (Mt(a2*a2, Kk, P, Q, a, b)
          - Mt(2*a2, Kk, P-1, Q, a, b)
          + Mt(k2*(k2+1), Kk-2, P, Q, a, b)
          - Mt(2*k2*a2, Kk-2, P+1, Q, a, b))
    d2 = (Mt(b2*b2, Kk, P, Q, a, b)
          - Mt(2*b2, Kk, P, Q-1, a, b)
          + Mt(k2*(k2+1), Kk-2, P, Q, a, b)
          - Mt(2*k2*b2, Kk-2, P, Q+1, a, b))
    return d1 + d2


def entries(x, y):
    """(S, T, V1, V2, U) for two basis functions (n, m, k, a, b), exact."""
    n1, m1, k1, a1, b1 = x
    n2, m2, k2, a2, b2 = y
    a, b, Kk, P, Q = a1+a2, b1+b2, k1+k2, n1+n2, m1+m2
    S = M(Kk, P, Q, a, b)
    V1 = M(Kk, P-1, Q, a, b)
    V2 = M(Kk, P, Q-1, a, b)
    U = M(Kk-1, P, Q, a, b)
    T = -F(1, 4) * (lap(x, y) + lap(y, x))
    return S, T, V1, V2, U


def energy(basis, Z, c):
    """Exact Rayleigh quotient <psi|H_Z|psi> / <psi|psi>."""
    n = len(basis)
    S = [[F(0)]*n for _ in range(n)]
    H = [[F(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            s, t, v1, v2, u = entries(basis[i], basis[j])
            h = t - Z*(v1+v2) + u
            S[i][j] = S[j][i] = s
            H[i][j] = H[j][i] = h
    num = sum(c[i]*c[j]*H[i][j] for i in range(n) for j in range(n))
    den = sum(c[i]*c[j]*S[i][j] for i in range(n) for j in range(n))
    return num/den


# --- the certified claim -------------------------------------------------------------------
BASIS = [(0, 0, 0, F(1), F(1)), (0, 0, 1, F(1), F(1)), (1, 0, 0, F(1), F(1)),
         (0, 1, 0, F(1), F(1)), (1, 0, 1, F(1), F(1)), (0, 1, 1, F(1), F(1)),
         (2, 0, 0, F(1), F(1)), (0, 0, 2, F(1), F(1)), (1, 1, 0, F(1), F(1)),
         (1, 1, 1, F(1), F(1)), (2, 0, 1, F(1), F(1)), (0, 2, 1, F(1), F(1)),
         (2, 1, 1, F(1), F(1)), (1, 2, 1, F(1), F(1)), (2, 2, 0, F(1), F(1))]
COEFFS = [F(-231, 1000), F(4, 25), F(49, 250), F(99, 200), F(-37, 125), F(-331, 1000),
          F(13, 250), F(1, 200), F(-121, 250), F(447, 1000), F(9, 500), F(21, 1000),
          F(-19, 500), F(-9, 250), F(9, 1000)]
Z_UPPER = F(99, 100)


def enclosure():
    """(lo, hi) = (1/2, Z_UPPER), the upper end certified by an exact strict inequality."""
    E = energy(BASIS, Z_UPPER, COEFFS)
    assert E < -Z_UPPER**2 / 2, "the trial function does not certify this Z"
    return F(1, 2), Z_UPPER


lo, hi = enclosure()
print(json.dumps({"interval": [str(lo), str(hi)]}))
