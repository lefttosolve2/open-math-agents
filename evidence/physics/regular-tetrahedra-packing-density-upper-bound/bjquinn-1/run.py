"""Rational certificate for empty volume in regular tetrahedron packings."""
import json
from fractions import Fraction as Q
from math import factorial, isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("Certificate inequality failed")


A, B = Q("0.1959132"), Q("0.1959133")
P, U = Q("3.14159265"), Q("3.14159266")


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
    require(Q(489, 100)**2 < 24)  # series norm <= 1/sqrt(24)
    require(Q(578, 1000)**2 > Q(1, 3))
    require((6*U*Q(75, 1000))**2 < 2)


# (caps, wedges) -> (inner radius in thousandths, samples with weights).
# The radii are in billionths. Integer weights are normalized per row.
DATA = {
    (1, 2): (390, [(536526895, 1)]),
    (0, 3): (745, [(821703861, 1)]),
    (3, 1): (715, [(10**9, 1)]),
    (2, 2): (842, [(10**9, 1)]),
    (1, 3): (556, [(649976968, 22229964), (656243685, 509789549),
                   (10**9, 467980487)]),
    (0, 4): (703, [(709958002, 120894188), (711574253, 21943194),
                   (876731692, 693474493), (881713218, 163688125)]),
    (4, 1): (840, [(10**9, 1)]),
    (3, 2): (924, [(10**9, 1)]),
    (2, 3): (927, [(10**9, 1)]),
    (1, 4): (794, [(843482853, 409163252), (846518648, 201774520),
                   (10**9, 389062228)]),
    (0, 5): (472, [(472000000, 2671694), (490406491, 45305538),
                   (493856216, 15076192), (598829837, 221785961),
                   (606610903, 75108819), (865389097, 295319459),
                   (873170163, 344732337)]),
}


def power_intervals(q):
    """Yield enclosing endpoints for q^k, k = 1,2,... in units 1/S."""
    require(0 <= q <= 1)
    lo = hi = S
    n, d = q.numerator, q.denominator
    while True:
        lo = lo*n//d
        hi = (hi*n + d-1)//d
        yield Q(lo, S), Q(hi, S)


S = 10**24
K = 1000


def moment_bound(h, atoms):
    # J_(2k) = 3(h^3-h^(2k))/(2k-3) minus the atom contributions.
    powers = [power_intervals((h/r)**2) for r, _ in atoms]
    hp = power_intervals(h*h)
    worst = Q(0)
    for k in range(1, K+1):
        a, b = next(hp)
        x, y = [3*(h**3-t)/(2*k-3) for t in (a, b)]
        lo, hi = min(x, y), max(x, y)
        top = Q(0)
        for (_, weight), gen in zip(atoms, powers):
            lower, upper = next(gen)
            lo -= weight*upper
            hi -= weight*lower
            top += weight*upper
        worst = max(worst, abs(lo)/k, abs(hi)/k)
    # For every k >= K, both unsigned contributions decrease separately.
    tail = max(3*h**3/(2*K-3), top)/K
    return max(worst, tail)


def local_bounds():
    # Two caps and one centered wedge. At least one cap is displaced,
    # with the sharp endpoint estimate from the angular separation argument.
    require(Q("0.5773")**2 < Q(1, 3))
    require(Q(2, 3)*Q("0.5773")-B > Q("0.188"))
    bounds = {(0, 1): 1-B, (0, 2): Q(1, 2)-B,
              (1, 1): Q(1, 2)-B, (2, 1): Q("0.188")}
    for n in range(3, 6):
        for w in range(1, n+1):
            c = n-w
            if (c, w) in bounds:
                continue
            inner, samples = DATA[c, w]
            h = Q(inner, 1000)
            norm = sum(m for r, m in samples)
            atoms = [(Q(r, 10**9), Q(3, 2)*(1-h*h)*Q(r, 10**9)*m/norm)
                     for r, m in samples]
            require(all(h <= r <= 1 and a > 0 for r, a in atoms))
            require(sum(a/r for r, a in atoms) == Q(3, 2)*(1-h*h))
            j0 = 1-h**3-sum(a for r, a in atoms)
            near = min((1-Q(c, 2)-w*ang)*j0 for ang in (A, B))
            if w > 1:
                near -= (w-1)*moment_bound(h, atoms)*Q(100, 489)
            # Fewer pieces, or same number with fewer wedge edges.
            prev = min(value for (i, j), value in bounds.items()
                       if i+j <= n and j <= w)
            far = h**3*prev
            bounds[c, w] = min(near, far)
            require(bounds[c, w] > 0)
    return [min(b for (c, w), b in bounds.items() if c+w <= n)
            for n in range(1, 6)]


def packing():
    angles()
    delta = local_bounds()
    print("Local void fractions, rounded down in units of 1e-9:",
          [int(x*10**9) for x in delta])
    # If the ball of radius R has too little void, successively force
    # a second, third, ..., sixth piece near the centre.
    t = [Q(x, 10000) for x in (108, 149, 604, 1548, 4120)]
    void = Q(1, 10**6)
    require(all(d*u**3 >= void for d, u in zip(delta, t)))
    require(6*A + sum(-Q("0.289")*u+Q("0.075")*u*u for u in t) > 1)
    # Increasing tests on nested subsets of the edges. Charge only
    # the largest successful ball at each point, using layer summation.
    trim, scale = Q("0.13"), Q("0.4713")
    require(Q("0.816")**2 < Q(2, 3) and 9*scale**2 < 2)
    total, previous = Q(0), Q(0)
    for j in range(1, 201):
        r = Q(j, 4000)
        R = scale*r
        m = max(trim, Q("4.1")*r)
        H = Q("0.816")*m
        require(2*r < m < Q(1, 2) and R < H and H > r)
        cost = Q("0.289")*r/(H-r)
        radicand = A*A-cost*cost
        require(radicand > 0)
        g = Q(isqrt(int(10**12*radicand)), 10**6)
        require(g > 0 and g*g + cost*cost <= A*A)
        length = 6*(1-2*m) - 8*r/g
        require(length > 0)
        total += length*(R**3-previous**3)
        previous = R
    # The charging radius never exceeds rho. The minimum trim is uniform.
    rho = t[-1]*previous
    H0 = Q("0.816")*trim
    require(2*rho < trim and 6*(A-Q("0.289")*rho/(H0-rho)) > 1)
    require(Q("1.415")**2 > 2)
    beta = total*(4*P/3)*void/(10*rho)*12/Q("1.415")
    print("Packing deficit in units of 1e-12, rounded down:",
          int(10**12*beta/(1+beta)))
    ceiling = Q("0.99999999")
    require(1/(1+beta) <= ceiling)
    print(json.dumps({"interval": ["4000/4671", str(ceiling)]}))


if __name__ == "__main__":
    packing()
