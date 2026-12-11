"""Finite correlated BB84 protocol certified by interval arithmetic."""
from math import factorial
from fractions import Fraction
import json
from mpmath import iv


def estimates(ctx, q_text, v_power, cutoff_multiplier, m_power):
    x = ctx.mpf
    q = x(q_text)
    one = x(1)
    a = 1 - 2 * q
    b = 2 * ctx.sqrt(q * (1 - q))
    v = x(2) ** v_power
    mu = ctx.sqrt(v)
    # T is integral. The displacement priors are conditioned and snapped to a 1/m grid.
    T = cutoff_multiplier * 2 ** ((v_power + 1) // 2)
    m_integer = 1 << m_power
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


def verify(ctx, q_text, v_power, cutoff_multiplier, m_power, n_power):
    # The certificate uses even square powers of two for m and even n.
    if m_power % 2 or min(v_power, m_power, n_power) < 1:
        raise ArithmeticError("invalid finite block sizes")
    e, b, mu, v, T, m, u, tau = estimates(
        ctx, q_text, v_power, cutoff_multiplier, m_power
    )
    q = ctx.mpf(q_text)
    a = 1 - 2 * q
    n = ctx.mpf(1 << n_power)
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
        n * (e - b) > 16,
    )
    if not all(checks):
        raise ArithmeticError("the block does not certify a positive rate")
    grid_size = 2 * T * (1 << m_power) + 1
    random_bits = (grid_size * (1 << (2 * m_power))).bit_length()
    if grid_size * (1 << (2 * m_power)) > (1 << random_bits):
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
        and iv.exp(16) > 2 * 12 * 320 * iv.exp(1) / (9 * iv.sqrt(concentration))
        and 9 / (640 * iv.exp(1) * iv.log(2)) > iv.mpf(1) / 256
    ):
        raise ArithmeticError("outer entropy constants failed")
    for q, variance, inner, outer in [("0.13397459", 20, 140, 52), (lo, 210, 1280, 432)]:
        eve, bob = verify(iv, q, variance, 48, inner, outer)
        print(
            "q =",
            q,
            "raw bits = 2^" + str(inner + outer),
            "n times affinity margin =",
            iv.nstr((1 << outer) * (eve - bob), 12),
        )
    print(json.dumps({"interval": [lo, hi]}))


if __name__ == "__main__":
    main()
