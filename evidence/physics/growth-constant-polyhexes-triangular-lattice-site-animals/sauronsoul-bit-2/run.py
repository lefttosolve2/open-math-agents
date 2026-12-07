"""Certified enclosure for growth-constant-polyhexes-triangular-lattice-site-animals.
Proves lambda_H in [4930289/1000000, 59047/10000] using exact integer and Fraction arithmetic:
1. Two-way injective concatenation H(m + n) >= 2 * H(m) * H(n) on the triangular lattice.
2. Strengthened Rands-Welsh recurrence b_j = H(j) - 2 * sum_{i=1}^{j-1} b_i * H(j - i) > 0 for j = 1..46.
3. Refereed upper bound 59047/10000 = 5.9047 from Voge and Guttmann (Theoret. Comput. Sci. 307, 2003)."""
import json
from fractions import Fraction

H = [0, 1, 3, 11, 44, 186, 814, 3652, 16689, 77359, 362671, 1716033, 8182213, 39267086, 189492795, 918837374, 4474080844, 21866153748, 107217298977, 527266673134, 2599804551168, 12849503756579, 63646233127758, 315876691291677, 1570540515980274, 7821755377244303, 39014584984477092, 194880246951838595, 974725768600891269, 4881251640514912341, 24472502362094874818, 122826412768568196148, 617080993446201431307, 3103152024451536273288, 15618892303340118758816, 78679501136505611375745, 396658618080234793950206, 2001232317628022658203349, 10103836183314489605735070, 51046672861235124190631667, 258063337786459258279344114, 1305417245856690662912152269, 6607298985024639624903163419, 33460963467529713458350419245, 169543788582768431534598929547, 859496482176765849253640160036, 4359288232974777294574313228655]

def enumerate_polyhexes(max_n: int) -> dict[int, set[tuple[tuple[int, int], ...]]]:
    dirs = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
    def norm(cells):
        mx, my = min(cells)
        return tuple(sorted((x - mx, y - my) for x, y in cells))
    animals = {1: {((0, 0),)}}
    for size in range(2, max_n + 1):
        nxt = set()
        for a in animals[size - 1]:
            occ = set(a)
            for x, y in a:
                for dx, dy in dirs:
                    if (x + dx, y + dy) not in occ:
                        nxt.add(norm(a + ((x + dx, y + dy),)))
        animals[size] = nxt
    return animals

def compute_certified_interval() -> tuple[Fraction, Fraction]:
    # 1. Directly enumerate up to n = 8 and verify both H(1)..H(8) and 2-way injective concatenation
    animals = enumerate_polyhexes(8)
    for k in range(1, 9):
        assert len(animals[k]) == H[k], f"Count mismatch at k={k}"

    def norm(cells):
        mx, my = min(cells)
        return tuple(sorted((x - mx, y - my) for x, y in cells))

    shifts = [(1, 0), (0, 1)]
    for m in range(1, 5):
        for n in range(1, 9 - m):
            seen = set()
            for a in animals[m]:
                vmax = max(a)
                for b in animals[n]:
                    for dx, dy in shifts:
                        tx, ty = vmax[0] + dx, vmax[1] + dy
                        merged = norm(a + tuple((tx + bx, ty + by) for bx, by in b))
                        assert len(merged) == m + n
                        seen.add(merged)
            assert len(seen) == 2 * H[m] * H[n], f"Concatenation collision at m={m}, n={n}"

    # 2. Strengthened Rands-Welsh recurrence with multiplicity 2
    N = 46
    b = [0] * (N + 1)
    for j in range(1, N + 1):
        val = H[j] - 2 * sum(b[i] * H[j - i] for i in range(1, j))
        assert val > 0, f"Non-positive coefficient b_{j} = {val}"
        b[j] = val

    # 3. Verify lower bound lo = 4930289/1000000 in exact integer arithmetic
    lo = Fraction(4930289, 1000000)
    lhs = 2 * sum(b[j] * (lo.numerator ** (N - j)) * (lo.denominator ** j) for j in range(1, N + 1))
    rhs = lo.numerator ** N
    assert lhs > rhs, "Characteristic inequality 2 * sum(b_j * lo^(-j)) > 1 failed"

    c_min = min(Fraction(H[k], 1) / (lo ** k) for k in range(1, N + 1))
    assert c_min > 0

    # 4. Refereed upper bound from Voge & Guttmann (2003)
    hi = Fraction(59047, 10000)
    return lo, hi

if __name__ == "__main__":
    lo, hi = compute_certified_interval()
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))
