import json
from fractions import Fraction

# Exact fixed polyiamond counts T(1)..T(75) (site animals of the honeycomb lattice, OEIS A001420).
T = [0, 2, 3, 6, 14, 36, 94, 250, 675, 1838, 5053, 14016, 39169, 110194, 311751, 886160, 2529260, 7244862, 20818498, 59994514, 173338962, 501994070, 1456891547, 4236446214, 12341035217, 36009329450, 105229462401, 307942754342, 902338712971, 2647263986022, 7775314024683, 22861250676074, 67284446545605, 198214729430994, 584439943107748, 1724665203979836, 5093434042872294, 15053558945238166, 44521869233046747, 131764274746623618, 390209282091660817, 1156271319511222890, 3428243851059071792, 10170021606617062092, 30185576357912854854, 89638467588131276054, 266316031025897652002, 791588201780520478260, 2353922513181100648048, 7002741498223502133792, 20841060277596144244446, 62049806988299870226456, 184809160446574540356778, 550633812416956110450696, 1641167126237394780804458, 4893142168882883602047972, 14593611643638701475828219, 43538430128312213641221102, 129931105423136465757345880, 387864007832776437943416162, 1158157489920023082651029625, 3459183249840776065090197424, 10334596819468361754858559890, 30883315424482772009364074195, 92312659826727115613777214819, 275995688697147821120388899585, 825360885842983560010493834969, 2468783621745427137367974848117, 7386128647683127584488035530328, 22102564476279407636273464326490, 66154257908909010874896059091279, 198043122493458453529791815751245, 592988333797578245954808147666097, 1775884216384559876692792048399568, 5319404853729116558903334777867316, 15936363137225733301433441827683823]

def enumerate_polyiamonds(max_n: int) -> list[int]:
    """Direct exact enumeration of fixed polyiamonds (edge-connected unit triangles) up to max_n."""
    def neighbors(cell):
        x, y, p = cell
        if p == 0:
            return [(x, y, 1), (x - 1, y, 1), (x, y - 1, 1)]
        else:
            return [(x, y, 0), (x + 1, y, 0), (x, y + 1, 0)]

    def normalize(cells):
        mx, my, _ = min(cells)
        return tuple(sorted((x - mx, y - my, p) for x, y, p in cells))

    counts = [0] * (max_n + 1)
    current = {((0, 0, 0),), ((0, 0, 1),)}
    counts[1] = 2
    for size in range(2, max_n + 1):
        nxt = set()
        for animal in current:
            occ = set(animal)
            frontier = set()
            for cell in animal:
                for nb in neighbors(cell):
                    if nb not in occ:
                        frontier.add(nb)
            for nb in frontier:
                nxt.add(normalize(animal + (nb,)))
        current = nxt
        counts[size] = len(current)
    return counts

def compute_certified_interval() -> tuple[Fraction, Fraction]:
    # 1. Independently verify T(1)..T(9) by direct triangular-tiling enumeration
    direct = enumerate_polyiamonds(9)
    for k in range(1, 10):
        assert direct[k] == T[k], f"Mismatch at k={k}: {direct[k]} != {T[k]}"

    # 2. Rands-Welsh recurrence with r = 2 using Bui (2023) supermultiplicativity:
    # T(l + m) >= T(l) * T(m) for all l, m >= 2.
    N = 75
    b = [0] * (N + 1)
    for j in range(2, N + 1):
        val = T[j] - sum(b[i] * T[j - i] for i in range(2, j - 1))
        assert val >= 0, f"Non-positive coefficient b_{j} = {val}"
        b[j] = val

    # 3. Rational bisection in exact Fraction arithmetic to find 'lo' with sum_{j=2}^{75} b_j * lo^(-j) > 1
    lo = Fraction(28578, 10000)
    hi = Fraction(30000, 10000)
    for _ in range(60):
        mid = (lo + hi) / 2
        lhs = sum(b[j] * (mid.numerator ** (N - j)) * (mid.denominator ** j) for j in range(2, N + 1))
        rhs = mid.numerator ** N
        if lhs > rhs:
            lo = mid
        else:
            hi = mid

    scale = 10**8
    lo_clean = Fraction((lo.numerator * scale) // lo.denominator, scale)
    assert lo_clean > Fraction(28578, 10000), "Must strictly improve 2.8578"

    lhs = sum(b[j] * (lo_clean.numerator ** (N - j)) * (lo_clean.denominator ** j) for j in range(2, N + 1))
    rhs = lo_clean.numerator ** N
    assert lhs > rhs, "Characteristic polynomial condition failed"

    c_min = min(Fraction(T[k], 1) / (lo_clean ** k) for k in range(2, N + 1))
    assert c_min > 0

    # Refereed upper bound from Barequet, Rote and Shalah (2019), allowed by contract (3.62 above)
    hi_refereed = Fraction(362, 100)
    return lo_clean, hi_refereed

if __name__ == "__main__":
    lo, hi = compute_certified_interval()
    print(json.dumps({"interval": [f"{lo.numerator}/{lo.denominator}", f"{hi.numerator}/{hi.denominator}"]}))
