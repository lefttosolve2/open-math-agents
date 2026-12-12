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
    require(Q(578, 1000)**2 > Q(1, 3))
    require((6*U*Q(75, 1000))**2 < 2)


# (caps, wedges) -> (inner radius in thousandths, samples with weights).
# The radii are in billionths. Integer weights are normalized per row.
DATA = {
    (1, 2): (435, [(541364131, 1000000000)]),
    (0, 3): (749, [(825175359, 777602409),
                   (830402460, 222397591)]),
    (3, 1): (715, [(1000000000, 1000000000)]),
    (2, 2): (820, [(1000000000, 1000000000)]),
    (1, 3): (633, [(644700901, 327787419),
                   (1000000000, 672212581)]),
    (0, 4): (768, [(768000000, 1172601),
                   (873601840, 998827399)]),
    (4, 1): (840, [(1000000000, 1000000000)]),
    (3, 2): (909, [(1000000000, 1000000000)]),
    (2, 3): (906, [(906000000, 293499966),
                   (1000000000, 706500034)]),
    (1, 4): (850, [(860616340, 304842424),
                   (862407006, 127303724),
                   (1000000000, 567853853)]),
    (0, 5): (555, [(586495143, 111288954),
                   (591807451, 76897288),
                   (836693198, 573915123),
                   (846256281, 237898635)]),
}


def kernel_bound(h, atoms):
    """Uniform bound by linear interpolation with a second derivative cap."""
    N, T = 16384, 10**15
    # Terms c * (linear*u + 1/(1+u)), u=sqrt(1-l + l*v^2).
    terms = [(h*h, Q(1), True), (Q(1), -h, True)]
    terms += [((h/r)**2, -weight/(r*r), False) for r, weight in atoms]
    curvature = error = Q(0)
    data = []
    for l, c, linear in terms:
        require(0 < l <= 1)
        second = Q(0)
        if l < 1:
            floor = isqrt(int(T*T*(1-l)))
            require(floor > 0)
            second = l*T/floor
        curvature += abs(c)*(2+second)
        error += (1+abs(c))/T
        n, d = l.numerator, l.denominator
        data.append(((d-n)*N*N, n, d*N*N, c.numerator, c.denominator, linear))

    worst = 0
    for j in range(N+1):
        total = 0
        for z, n, d, a, b, linear in data:
            u = isqrt((z+n*j*j)*T*T//d)
            numerator = T*T + (u*(T+u) if linear else 0)
            total += a*numerator//(b*(T+u))
        worst = max(worst, abs(total))
    return h*h*(Q(worst, T) + error + curvature/(8*N*N))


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
                near -= (w-1)*kernel_bound(h, atoms)/(2*P)
            # Fewer pieces, or same number with fewer wedge edges.
            prev = min(value for (i, j), value in bounds.items()
                       if i+j <= n and j <= w)
            far = h**3*prev
            bounds[c, w] = min(near, far)
            require(bounds[c, w] > 0)
    return [min(b for (c, w), b in bounds.items() if c+w <= n)
            for n in range(1, 6)]


def edge_score(t):
    # Lower bound for F-2V/3 at nearest-edge distance t or less.
    require(0 < t < 1)
    scale = 10**12
    z = Q(isqrt(int((1-t*t)*scale*scale)), scale)
    return A/3-Q(".05002")*(1-z**3)-Q(".0321")*t**3+Q(".01249")*t**4


def local_score():
    d = local_bounds()
    print("Local void fractions, rounded down in units of 1e-9:",
          [int(x*10**9) for x in d])
    display = (80400000, 30400000, 650200, 74700, 7843)
    require(all(x >= Q(v, 10**8) for x, v in zip(d, display)))
    require((Q(".05002")*9*P)**2 > 2)
    require((Q(".0321")*18)**2*3 > 1)
    require((Q(".01249")*36*U)**2 < 2)
    require(4*Q(".01249") < 3*Q(".0321"))
    k = Q(".226")
    require(2*(P*k)**2 > 1)
    require(1-Q(9, 8)*(k*k+(k/3)**2) > Q(".96")**2)
    require(U*k/3 < Q(8, 3)*Q(".96"))
    require(A/3-k**3/24 > Q(".0648"))
    t = [Q(x, 10000) for x in (341, 471, 1696, 3489, 7394)]
    small = Q(".0000317")
    large = Q(".0017")
    require(len(t) == len(d) == 5 and t == sorted(t))
    require(all(x*u**3 >= small for x, u in zip(d, t)))
    excess = (A-1)/3 + sum(min(Q(".0648"), edge_score(u)) for u in t)
    require(3*excess > 2*large)
    print("Six-piece score excess in billionths, rounded down:",
          int(excess*10**9))
    return small, large, t[-1]


def chord_coefficient(r, m):
    # Sphere of radius H about the point where multiplicity is tested.
    H = min(4*r, Q("1.34")*(m-r))
    require(2*r < m < Q(1, 2) and H > r and 2*H+2*r < Q(".816"))
    require((Q(".5")-A)*Q("1.34") < Q(".408"))
    require(Q(".204")*H >= Q(".16")*r)
    require(Q(".16")*2*P > 1)
    x = r/H
    k = Q(".289")*x/A
    a = A-Q(".075")*(x*k)**2
    b = Q(".289")*x-Q(".15")*x*x*k
    require(0 < x < 1 and 0 < b < a)
    g = Q(isqrt(int(10**12*(a*a-b*b))), 10**6)
    require(g > 0 and g*g+b*b <= a*a)
    require(Q(".408")*r/H >= g/2)
    return g


def packing():
    angles()
    small, large, t = local_score()
    trim = Q(".114")
    scale = Q(".4714")
    require(9*scale**2 < 2)
    require(Q(".816")**2 < Q(2, 3))
    vertex = Q(".0438")
    require((3*A-Q(1, 2))/2 > vertex)
    total, previous = 0, Q(0)
    for j in range(1, 324):
        r = Q(j, 5000)
        R = scale*r
        m = max(trim, Q("2.8")*r)
        require(R < Q(".816")*m)
        g = chord_coefficient(r, m)
        length = 6*(1-2*m)-8*r*(1-vertex)/g
        require(length > 0)
        total += length*(R**3-previous**3)
        previous = R

    R, rho = previous, t*previous
    mix = small/large
    require(0 < mix < 1)
    mult = 2*((1-mix)*rho/chord_coefficient(rho, trim)
              + mix*R/chord_coefficient(R, trim))
    require(Q("1.415")**2 > 2)
    beta = total*(4*P/3)*small*12/(Q("1.415")*mult)
    print("Packing deficit in units of 1e-12, rounded down:",
          int(10**12*beta/(1+beta)))
    ceiling = Q(3999999, 4000000)
    require(1/(1+beta) <= ceiling)
    print(json.dumps({"interval": ["4000/4671", str(ceiling)]}))


if __name__ == "__main__":
    packing()
