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
    (5, 1): (889, [(1000000000, 1000000000)]),
    (4, 2): (937, [(1000000000, 1000000000)]),
    (3, 3): (945, [(945000000, 212517570),
                   (1000000000, 787482430)]),
    (2, 4): (937, [(937506218, 176386067),
                   (937789771, 195983355),
                   (1000000000, 627630577)]),
    (1, 5): (926, [(938656267, 437152788),
                   (939930877, 123361975),
                   (1000000000, 439485238)]),
    (0, 6): (836, [(836000000, 334972),
                   (836082569, 31432536),
                   (882421533, 536572850),
                   (885771947, 84330306),
                   (1000000000, 347329335)]),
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
    for n in range(3, 7):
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
            for n in range(1, 7)]


def outer_surface(scale):
    # q_i = ordered signed face distances, in units of R.
    limit = Q("0.61")
    def check(x, y, z):
        require(3*scale**2*(x*x+y*y+z*z+(x+y+z)**2) < 4)

    # All three nonpositive. The absolute sum is at most limit.
    check(-limit, 0, 0)
    # First two nonpositive, third in [0,1].
    for x in (-limit, 0):
        for y in (-limit, 0):
            for z in (0, 1):
                check(x, y, z)
    # (-a,b,c) with 0<=b<=c and b+2c <= 2+1.03a.
    for a in (Q(0), limit):
        s = 2 + Q("1.03")*a
        check(-a, 0, 0)
        check(-a, 0, s/2)
        check(-a, s/3, s/3)
    require(Q("1.03")/4 >= Q("0.5")-Q("0.289")+Q("0.075")*limit)
    require(Q("0.289") > 2*Q("0.075")*limit)
    # Even at t=0.61, a cap covers more than G(t).
    require((1-limit)/2 > A-Q("0.289")*limit+Q("0.075")*limit**2)


def chord_coefficient(x):
    # Tangent to G(x*z) at z=k, then Cauchy-Schwarz.
    k = Q("0.289")*x/A
    a = A-Q("0.075")*(x*k)**2
    b = Q("0.289")*x-Q("0.15")*x*x*k
    require(0 < x < 1 and 0 < b < a)
    g = Q(isqrt(int(10**12*(a*a-b*b))), 10**6)
    require(g > 0 and g*g+b*b <= a*a)
    return g


def packing():
    angles()
    delta = local_bounds()
    print("Local void fractions, rounded down in units of 1e-9:",
          [int(x*10**9) for x in delta])
    display = (80400000, 30400000, 650200, 74700, 7843, 3638)
    require(all(d >= Q(v, 10**8) for d, v in zip(delta, display)))
    t = [Q(x, 10000) for x in (216, 298, 1072, 2205, 4673, 6036)]
    void = Q("0.000008")
    scale = Q("0.64")
    outer_surface(scale)
    require(len(delta) == len(t) == 6 and t == sorted(t))
    require(t[-1] < Q("0.61") and 9*(scale*t[-1])**2 < 2)
    require(all(d*u**3 >= void for d, u in zip(delta, t)))
    area = 7*A + sum(-Q("0.289")*u+Q("0.075")*u*u for u in t)
    print("Required area in millionths, rounded down:", int(area*10**6))
    require(area > Q("1.000655"))

    trim = Q("0.136")
    require(Q("0.816")**2 < Q(2, 3))
    vertex = Q("0.0438")
    require((3*A-Q(1, 2))/2 > vertex)
    total, previous = 0, Q(0)
    for j in range(1, 217):
        r = Q(j, 4000)
        R = scale*r
        m = max(trim, Q("3.8")*r)
        H = Q("0.816")*m
        require(2*r < m < Q(1, 2) and R < H and H > r)
        require(4*R < Q("0.816"))
        g = chord_coefficient(r/(H-r))
        length = 6*(1-2*m) - 8*r*(1-vertex)/g
        require(length > 0)
        total += length*(R**3-previous**3)
        previous = R

    rho = t[-1]*previous
    H0 = Q("0.816")*trim
    require(2*rho < trim and H0 > rho)
    g0 = chord_coefficient(rho/(H0-rho))
    require(Q("1.415")**2 > 2)
    beta = total*(4*P/3)*void*g0/(2*rho)*12/Q("1.415")
    print("Packing deficit in units of 1e-12, rounded down:",
          int(10**12*beta/(1+beta)))
    ceiling = Q("0.9999999")
    require(1/(1+beta) <= ceiling)
    print(json.dumps({"interval": ["4000/4671", str(ceiling)]}))


if __name__ == "__main__":
    packing()
