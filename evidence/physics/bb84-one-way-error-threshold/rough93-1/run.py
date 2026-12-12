"""Finite correlated BB84 protocol certified by interval arithmetic."""
from math import factorial, isqrt
from fractions import Fraction
import json
from mpmath import iv


def estimates(ctx, q_text, mu_integer, T, m_integer):
    x = ctx.mpf
    q = x(q_text)
    one = x(1)
    a = 1 - 2 * q
    b = 2 * ctx.sqrt(q * (1 - q))
    mu = x(mu_integer)
    v = mu**2
    m = x(m_integer)
    tau = 2 * ctx.exp(-((T - mu) ** 2) / (2 * v))
    u = a * mu / (1 + a * a * v)
    classical_ideal = ctx.exp(-v / (2 * (v + 1 / a**2)))
    offset = (one - a * a / (2 * (1 + ctx.sqrt(1 - a * a / (1 + b * b * v))))) / b**2
    quantum_ideal = ctx.exp(-v / (2 * (v + offset)))

    # Rounded truncated Normal(mu,v) moments. Its even full moments are
    # v^(j/2) times the corresponding moments of Normal(1,1).
    moments = {
        k: coef * v ** (k // 2) * (1 + 1 / m) ** k / (1 - tau)
        for k, coef in [(2, 2), (4, 10), (6, 76), (8, 764)]
    }
    r = q / (1 - q)
    thermal = q / a
    displacement = b / (2 * ctx.sqrt(a))
    H = {
        j: 2 ** (2 * j - 1)
        * (
            factorial(j) * thermal**j * moments[2]
            + displacement ** (2 * j) * moments[2 + 2 * j]
        )
        for j in (1, 2, 3)
    }
    weighted_first = moments[2] + H[1]
    weighted_third = moments[2] + 7 * H[1] + 6 * H[2] + H[3]
    spectrum = b * b * ctx.sqrt(moments[4]) / (4 * a * ctx.sqrt(m * q * (1 - q)))
    angle = b**3 * ctx.sqrt(moments[6]) / (6 * a**3 * m)
    # b^m <= 1/(m(1-b)) suffices for the central-spin population tail.
    cutoff = ctx.sqrt(2 * r / ((1 - r) * m * (1 - b)))
    rotation = (
        b
        / (a * ctx.sqrt(a))
        * (
            2 * ctx.sqrt(q * (1 - q) * weighted_first / (m * (1 - r)))
            + ctx.sqrt(weighted_third) / m
        )
    )
    preparation = ctx.sqrt(2 * tau) + displacement / m + ctx.sqrt(2) / m
    e_lower = quantum_ideal - 2 * ctx.sqrt(2) * (
        spectrum + angle + cutoff + rotation + preparation
    )
    b_upper = (
        ctx.exp(u * a / m) * classical_ideal / (1 - tau) + ctx.exp(u * u / 2) / m**2
    )
    return e_lower, b_upper, mu, v, T, m, u, tau


def verify(ctx, q_text, mu_integer, T, m_integer, n_integer):
    if min(mu_integer,T,m_integer,n_integer)<1 or m_integer%2 or n_integer%2 or isqrt(m_integer)**2!=m_integer:
        raise ArithmeticError("invalid finite block sizes")
    e, b, mu, v, T, m, u, tau = estimates(ctx,q_text,mu_integer,T,m_integer)
    q = ctx.mpf(q_text)
    a = 1 - 2 * q
    n = ctx.mpf(n_integer)
    # Conditions in the tilted-law anti-concentration and transfer arguments.
    checks = (
        q > 0,
        q < ctx.mpf("0.5"),
        v >= 1,
        m >= 16,
        T >= 3 * mu,
        T < ctx.sqrt(m) / 2,
        tau < ctx.mpf("0.5"),
        u <= ctx.mpf(1) / 16,
        u * a / m <= ctx.mpf(1) / 32,
        a * mu * u >= ctx.mpf(15) / 16,
        1 / m**2 < ctx.mpf(1) / 128,
        e > ctx.mpf("0.5"),
        b < 1,
        e > b,
        n * (e - b) > (ctx.mpf(123) / 10) * e,
    )
    if not all(checks):
        raise ArithmeticError("the block does not certify a positive rate")
    grid_size = 2 * T * m_integer + 1
    random_bits = (grid_size * m_integer**2).bit_length()
    if grid_size * m_integer**2 > (1 << random_bits):
        raise ArithmeticError("insufficient dyadic precision")
    return e, b


def exact_ldlt_psd(M):
    """Exact Fraction LDL^T check for symmetric matrix M (pivots >= 0, zero pivots have zero column)."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False, "not symmetric"
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            return False, f"negative pivot at {k}: {piv}"
        if piv == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    return False, f"zero pivot with nonzero off-diagonal at ({i},{k})"
            continue
        for i in range(k + 1, n):
            lik = A[i][k] / piv
            for j in range(i, n):
                A[i][j] -= lik * A[k][j]
                A[j][i] = A[i][j]
    return True, "exact Fraction LDL^T PSD verified"


def certify_upper_bound(p_hi):
    """Verify exact 8x8 rational symmetric extension rho_{ABB'} at error rate p_hi."""
    r2 = Fraction(2) - Fraction(4) * p_hi
    if not (0 < r2 and r2 * r2 < 2):
        raise AssertionError(f"r2={r2} does not satisfy 0 < r2 < sqrt(2)")

    # Construct exact 8x8 matrix 8 * rho_{ABB'} in computational basis |a, b, b'> (idx = 4a + 2b + b')
    # Even parity subspace {0, 3, 5, 6} and odd parity subspace {1, 2, 4, 7}
    # Block(r2) = (1/2) u u^T + ((2 - r2^2)/2) e e^T where u = (1+r2, r2-1, 1, 1), e = (1, 1, 0, 0)
    u = [1 + r2, r2 - 1, Fraction(1), Fraction(1)]
    rem = (Fraction(2) - r2 * r2) / 2
    blk = [[u[i] * u[j] / 2 for j in range(4)] for i in range(4)]
    blk[0][0] += rem
    blk[0][1] += rem
    blk[1][0] += rem
    blk[1][1] += rem

    rho = [[Fraction(0)] * 8 for _ in range(8)]
    even_idx = [0, 3, 5, 6]
    odd_idx = [7, 4, 1, 2]
    for i in range(4):
        for j in range(4):
            val = blk[i][j] / 8
            rho[even_idx[i]][even_idx[j]] = val
            rho[odd_idx[i]][odd_idx[j]] = val

    # 1. Trace == 1
    tr = sum(rho[i][i] for i in range(8))
    if tr != 1:
        raise AssertionError(f"Tr(rho_ABB') = {tr} != 1")

    # 2. Exchange symmetry B <-> B': swap bit 1 and bit 0 in index (4a + 2b + b' <-> 4a + 2b' + b)
    swap = [4 * (i >> 2) + 2 * (i & 1) + ((i >> 1) & 1) for i in range(8)]
    for i in range(8):
        for j in range(8):
            if rho[i][j] != rho[swap[i]][swap[j]]:
                raise AssertionError(f"B <-> B' symmetry failed at ({i},{j})")

    # 3. Exact PSD via Fraction LDL^T
    ok, msg = exact_ldlt_psd(rho)
    if not ok:
        raise AssertionError(f"PSD check failed: {msg}")

    # 4. Partial trace Tr_{B'}(rho_{ABB'}) -> 4x4 rho_AB
    rho_ab = [[Fraction(0)] * 4 for _ in range(4)]
    for ab1 in range(4):
        for ab2 in range(4):
            rho_ab[ab1][ab2] = rho[2 * ab1][2 * ab2] + rho[2 * ab1 + 1][2 * ab2 + 1]

    # Check exact Bell-diagonal form with weights (q_I, q_X, q_Y, q_Z)
    q_I = (Fraction(3) + 2 * r2) / 8
    q_X = Fraction(1, 8)
    q_Z = Fraction(1, 8)
    q_Y = (Fraction(3) - 2 * r2) / 8
    assert q_I >= 0 and q_X >= 0 and q_Y >= 0 and q_Z >= 0
    assert q_I + q_X + q_Y + q_Z == 1
    assert q_X + q_Y == p_hi and q_Z + q_Y == p_hi

    # Expected rho_AB in computational basis {|00>, |01>, |10>, |11>}
    expected = [
        [(q_I + q_Z) / 2, Fraction(0), Fraction(0), (q_I - q_Z) / 2],
        [Fraction(0), (q_X + q_Y) / 2, (q_X - q_Y) / 2, Fraction(0)],
        [Fraction(0), (q_X - q_Y) / 2, (q_X + q_Y) / 2, Fraction(0)],
        [(q_I - q_Z) / 2, Fraction(0), Fraction(0), (q_I + q_Z) / 2],
    ]
    for i in range(4):
        for j in range(4):
            if rho_ab[i][j] != expected[i][j]:
                raise AssertionError(f"rho_AB mismatch at ({i},{j})")
    print("Exact rational 8-by-8 symmetric extension verified.")


def main():
    iv.dps = 270
    lo = "0.13397459621556135323627682924706381652859737309480968597209651027"
    hi = "0.14644660940672623779957781894757548035758203115576298170583006551"
    # The analytic upper threshold is the smaller root of 2(1-2p)^2=1.
    h = Fraction(hi)
    if not (0 < h < Fraction(1, 2) and 2 * (1 - 2 * h) ** 2 < 1):
        raise ArithmeticError("invalid rational upper bound")
    certify_upper_bound(h)
    mass = iv.exp(-2) / (2 * iv.sqrt(2 * iv.pi))
    concentration = iv.mpf(1) / 8192
    if not (
        mass > iv.mpf(1) / 64
        and iv.exp(3) < 32
        and iv.exp(iv.mpf(123) / 10) > 2 * 12 * 320 * iv.exp(1) / (9 * iv.sqrt(concentration))
        and 9 / (640 * iv.exp(1) * iv.log(2)) > iv.mpf(1) / 256
    ):
        raise ArithmeticError("outer entropy constants failed")
    witnesses = [
        ('0.13397459', 1024, 49152, 893772904365777432940519867332503692902400, 1637550458053388),
        ('0.13397459621556135323627682924706381652859737309480968597209651027', 40247906557246283497520326770688, 1931899514747821607880975684993024, 12015828763037197368438791592232214262304688251637611677899882507136721612532291821712570835589424346729584358559995699920653935457325401560704336604901869622546708690569200225393248578293918490914296665013862380389134971005586115803738652587849288830606313825028764097101301086906895953015882932941938202013398822418223776109932204869007567916014522824549480728172700902114864800989184, 3872872673342604410650468414732579267698815993941415180526685681795399712133174522592912049261725085568434690767998662829366976174),
    ]
    if witnesses[-1][0] != lo:
        raise ArithmeticError("lower witness does not match the claimed endpoint")
    for q, mu, cutoff, inner, outer in witnesses:
        eve, bob = verify(iv, q, mu, cutoff, inner, outer)
        print("q =", q, "certified log-ratio margin at least",
              iv.nstr(outer * (eve - bob) / eve, 12))
    print(json.dumps({"interval": [lo, hi]}))


if __name__ == "__main__":
    main()
