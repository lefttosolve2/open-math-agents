"""A rigorous one-sided enclosure of the largest Lyapunov exponent lambda_1 of the
Lorenz attractor (sigma=10, rho=28, beta=8/3, natural logarithm per unit time).

Output: [0, 141], i.e. 0 <= lambda_1 <= 141.  This is a rigorous upper bound, not an
estimate of the numerical value (~0.9056).

Criterion (complete proof; see README.md).  Write
  V(x,y,z) = rho*x^2 + sigma*y^2 + sigma*(z - 2*rho)^2,
  Q(x,y,z) = rho*x^2 + y^2 + beta*(z - rho)^2.
For the Lorenz field F(x,y,z) = (sigma*(y-x), x*(rho-z) - y, x*y - beta*z) one computes
  dV/dt = -2*sigma*(Q - beta*rho^2).
On {Q <= beta*rho^2}: |x| <= sqrt(beta*rho), |y| <= rho*sqrt(beta), 0 <= z <= 2*rho, hence
  V <= rho*(beta*rho) + sigma*beta*rho^2 + sigma*(2*rho)^2 = 54357.33...
Therefore the ellipsoid B = {V <= 54358} is forward invariant: on its boundary
V = 54358 > 54357.33 >= max V over {Q <= beta*rho^2}, so Q > beta*rho^2 there and
dV/dt < 0.  Every orbit eventually enters B, so the Lorenz attractor lies in B.
On B: x^2 <= 54358/28, y^2 <= 54358/10, (z-56)^2 <= 54358/10.
The Jacobian is DF = [[-sigma, sigma, 0], [rho-z, -1, -x], [y, x, -beta]], so
  ||DF||_F^2 = sigma^2 + sigma^2 + (rho-z)^2 + 1 + 2*x^2 + y^2 + beta^2
            <= 201 + 64/9 + (28 + sqrt(5435.8))^2 + 2*(54358/28) + 54358/10 < 141^2
(the program checks the last inequality with exact rationals).  The variational
equation dJ/dt = DF(Phi_t) J, J(0) = I gives d||J||^2/dt <= 2*141*||J||^2, so by
Gronwall ||J(t)|| <= exp(141 t) and (1/t)*log||J(t)|| <= 141 for all t > 0.  By the
Oseledets theorem for the SRB measure, lambda_1 = lim (1/t)*log||DPhi_t(p)|| for
mu-a.e. p, hence lambda_1 <= 141.  The lower end 0 is the trivial bound allowed by
the problem.  This certifies a crude bound; it does not certify 0.9056.
"""
from fractions import Fraction
import json

# --- exact rational check of the Gronwall constant -------------------------
# V <= C on B, with C = 54358
C = Fraction(54358)
rho, sigma, beta = Fraction(28), Fraction(10), Fraction(8, 3)

# max of V over {Q <= beta*rho^2}: rho*x^2 <= beta*rho^2, y^2 <= beta*rho^2,
# |z - 2*rho| <= 2*rho  (because |z - rho| <= rho)
Vmax = rho * (beta * rho) + sigma * (beta * rho ** 2) + sigma * (2 * rho) ** 2
assert Vmax < C, Vmax

# on B: x^2 <= C/rho, y^2 <= C/sigma, (z-2*rho)^2 <= C/sigma, so |z - rho| <= rho + sqrt(C/sigma)
# take a rational S with S^2 >= C/sigma, then (rho - z)^2 <= (rho + S)^2
S = Fraction(7374, 100)
assert S * S >= C / sigma          # 73.74^2 = 5437.6 >= 5435.8
frob_sq = (sigma ** 2 + sigma ** 2 + 1 + beta ** 2) + (rho + S) ** 2 + 2 * (C / rho) + (C / sigma)
assert frob_sq < 141 ** 2, frob_sq

lo, hi = Fraction(0), Fraction(141)
print("lower end: 0 (trivial)")
print("upper end: 141 (Gronwall with ||DF||_F <= 141 on the invariant ellipsoid V <= 54358)")
print(json.dumps({"interval": [str(lo), str(hi)]}))
