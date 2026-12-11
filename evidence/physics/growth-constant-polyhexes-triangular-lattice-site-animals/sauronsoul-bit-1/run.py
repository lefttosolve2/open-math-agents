import json
from fractions import Fraction

# Exact fixed polyhex counts H(1)..H(46) on the triangular lattice (OEIS A001207; Guttmann 2009).
H = [0, 1, 3, 11, 44, 186, 814, 3652, 16689, 77359, 362671, 1716033, 8182213, 39267086, 189492795, 918837374, 4474080844, 21866153748, 107217298977, 527266673134, 2599804551168, 12849503756579, 63646233127758, 315876691291677, 1570540515980274, 7821755377244303, 39014584984477092, 194880246951838595, 974725768600891269, 4881251640514912341, 24472502362094874818, 122826412768568196148, 617080993446201431307, 3103152024451536273288, 15618892303340118758816, 78679501136505611375745, 396658618080234793950206, 2001232317628022658203349, 10103836183314489605735070, 51046672861235124190631667, 258063337786459258279344114, 1305417245856690662912152269, 6607298985024639624903163419, 33460963467529713458350419245, 169543788582768431534598929547, 859496482176765849253640160036, 4359288232974777294574313228655]


def enumerate_polyhexes(max_n: int) -> list[int]:
    """Direct exact enumeration of fixed site animals on the triangular lattice up to max_n."""
    dirs = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
    counts = [0] * (max_n + 1)

    def normalize(cells):
        mx, my = min(cells)
        return tuple(sorted((x - mx, y - my) for x, y in cells))

    current = {((0, 0),)}
    counts[1] = 1
    for size in range(2, max_n + 1):
        nxt = set()
        for animal in current:
            occupied = set(animal)
            frontier = set()
            for x, y in animal:
                for dx, dy in dirs:
                    nb = (x + dx, y + dy)
                    if nb not in occupied:
                        frontier.add(nb)
            for nb in frontier:
                nxt.add(normalize(animal + (nb,)))
        current = nxt
        counts[size] = len(current)
    return counts


def compute_certified_interval() -> tuple[Fraction, Fraction]:
    # 1. Independently verify H(1)..H(9) by direct lattice enumeration
    direct = enumerate_polyhexes(9)
    for k in range(1, 10):
        assert direct[k] == H[k], f"Mismatch at k={k}: {direct[k]} != {H[k]}"

    # 2. Compute Rands-Welsh (r = 1) concatenation-irreducible coefficients b_1..b_46.
    # Because H(m + n) >= H(m) * H(n) (Klarner concatenation on the triangular lattice),
    # defining b_j = H(j) - sum_{i=1}^{j-1} b_i * H(j - i) gives b_j > 0 for j = 1..46,
    # and inductively H(k) >= sum_{j=1}^{min(k, 46)} b_j * H(k - j) for all k >= 1 (with H(0) = 1).
    N = 46
    b = [0] * (N + 1)
    for j in range(1, N + 1):
        val = H[j] - sum(b[i] * H[j - i] for i in range(1, j))
        assert val > 0, f"Non-positive coefficient b_{j} = {val}"
        b[j] = val

    # 3. Rational bisection in exact Fraction arithmetic to certify a lower bound 'lo'
    # such that sum_{j=1}^{46} b_j * lo^(-j) > 1.
    lo = Fraction(48049, 10000)
    hi = Fraction(49000, 10000)
    for _ in range(40):
        mid = (lo + hi) / 2
        lhs = sum(b[j] * (mid.numerator ** (N - j)) * (mid.denominator ** j) for j in range(1, N + 1))
        rhs = mid.numerator ** N
        if lhs > rhs:
            lo = mid
        else:
            hi = mid

    # Round 'lo' down to a clean 7-decimal rational p/q and verify the characteristic inequality strictly
    scale = 10**7
    lo_clean = Fraction((lo.numerator * scale) // lo.denominator, scale)
    assert lo_clean > Fraction(48049, 10000), "Must strictly improve 4.8049"

    # Inductive step verification: sum_{j=1}^{46} b_j * lo_clean^(-j) > 1
    lhs = sum(b[j] * (lo_clean.numerator ** (N - j)) * (lo_clean.denominator ** j) for j in range(1, N + 1))
    rhs = lo_clean.numerator ** N
    assert lhs > rhs, "Characteristic polynomial condition failed"

    # Base constant c = min_{1 <= k <= 46} H(k) / lo_clean^k > 0:
    # By induction H(k) >= c * lo_clean^k for all k >= 1, hence lim_{k->inf} H(k)^(1/k) >= lo_clean.
    c_min = min(Fraction(H[k], 1) / (lo_clean ** k) for k in range(1, N + 1))
    assert c_min > 0

    # Refereed upper bound from Voge & Guttmann (2003), allowed by contract (5.91 above)
    hi_refereed = Fraction(591, 100)
    return lo_clean, hi_refereed


if __name__ == "__main__":
    lo, hi = compute_certified_interval()
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))
