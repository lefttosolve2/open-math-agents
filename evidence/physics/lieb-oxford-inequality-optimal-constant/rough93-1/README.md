# A fixed-charge and lens bound for the Lieb–Oxford constant

The exact enclosure is [1.4442, 1.4507927586148226734825734871064764000620].
The lower endpoint is the BCC bound allowed by the problem.
The upper computation builds on [PR #244474 by SimonkingCat](https://github.com/lefttosolve2/open-math-agents/pull/244474), head 1c0eff7a6c11d9706ea00a8672aef943c6cdfe24, and the cited analytic reduction of [Palsson, arXiv:2612.12980v1](https://arxiv.org/html/2612.12980v1).
This refinement keeps the charge and lens parameters, uses a fourth-order Taylor polynomial, and exploits symmetry of the triangular averaging weight. It lowers the previous draft endpoint by about $1.41\times10^{-21}$. The analytic reduction awaits mathematical review.

## Fixed-charge averaging estimate

Use the preprint's notation and normalized volume measure, with L denoting
the expected overlap energy. For a smooth positive Schwartz marginal,
Eq. (6) and Proposition S8 give D[ρ] − V_ee ≤ (9/10) I − J_E/200 − L.
Here J_E and L are nonnegative. All lemma numbers refer to that preprint.
Let q_u = 1/r_u and A_4(u) = ∫q_u^4 dν.

Fix z = 993/1000 and u = z^3 in the closed charge window of Lemma S14.
Lemma S5 shows that v(t)/t^(2/3) is nonincreasing on (0,1]. Lemma S6(i)
and W ≥ 0 give J_E ≥ (3/8) ∫_0^u W(t)v(t) dt ≥ (3/8) v(u) M(u)/z^2,
where M(u) = ∫_0^u W(t)t^(2/3) dt.
Lemma S4 and Z′(u) = (2/3)∇q_u give
‖∇q_u‖² ≤ (9/4)v(u) ≤ 6z² J_E/M(u).
The integral M(u) is positive and rational by substituting t = x^3
in Eq. (S71).

Set h = 35953/100000000, s = u+h and x = 1-s. The ratio
Δ(t)/t^(2/3) is nondecreasing by the proof of Lemma S9. Thus
Δ(t) ≥ Δ(s) for s ≤ t < 1. For f(t)=t^(-4/3), the fourth-order Taylor
polynomial at 1 is a lower bound on 0<t≤1, since the fifth derivative
and the fifth power of (t-1) have the same sign. Define
T(x)=1+4x/3+14x²/9+140x³/81+455x⁴/243. Integrating
(3/8)(T(1-t)-1) from s to 1 gives
W=x²/4+7x³/36+35x⁴/216+91x⁵/648, so Δ(s)≤J_E/W.

As s−h=u and s+h<1, the second difference of B is at most
(2/9)h² A_4(u), by B″(t)=−(2/9)A_4(t) and monotonicity.
For t^(2/3) the same second difference is (2/9)h² times the
average of f under the normalized triangular weight on [s−h,s+h].
This weight has mean s and variance h²/6. Since f″(t)≥28/9 there,
the average is at least f(s)+(14/9)(h²/6)≥T(x)+7h²/27.
Using B(t)≤I t^(2/3) at the endpoints and
B(s)=I s^(2/3)−Δ(s) shows A_4(u)≥Q I−K J_E for
Q=T(x)+7h²/27 and K=9/(h²W).

## Lens estimate for the overlap energy

Keep ε=1/500, β=2/499 and a=199/200 from Eq. (S110), so the
weight ratio in Lemma S12 stays 27/25. Write b=1−β>a.
In Step 3 of Lemma S11, consider a close pair with distance d<2aR,
R=r_u(y), midpoint m, and unit direction e. Replace the midpoint
sphere by the intersection of the open balls of radius bR centered
at m±aRe. Both actual sites are on the segment between these auxiliary
centers. By convexity of the norm, every lens point is at distance
less than bR from both sites.

The average of squared distances from a lens point to the auxiliary
centers is its squared distance from m plus a²R². The lens point
is therefore less than R sqrt(b²−a²) from m. The midpoint is within
sqrt(2)aR of the observation center y by Step 3 of Lemma S11.
The inequality sqrt(2)a + sqrt(b²−a²) < 3/2 follows using the rational
upper bounds 71/50 and 1/20 for the square roots. Thus the lens lies
within 3R/2 of y. The radius condition on the preprint's set H gives
r_u≥bR there, and both sites are counted in the occupancy.

The lens has normalized volume VR³, V=(2b+a)(b−a)²/2, obtained by
integrating two caps of height (b−a)R with volume measure
dν=3d³x/(4π). At any point in k≥1 lenses there are k distinct sites
from the discarded set and at least one partner from the separated
set. This is the occupancy count in the original Step 3. Integrating
the count replaces ℓ³ by V in that step. The enclosing 3R/2 ball still
applies in Step 4, so the same replacement holds in the integrated
inequality of Lemma S11.

Insert this bound for Lemma S11 into Lemma S14. It gives
p A_4(u) ≤ A ‖∇q_u‖² + C L, where p=1−25/(27u), A=312500000000
is Lemma S13's coefficient, and
C=6(3/2)^3(1+β)^7/[V(1−β)^3 g(u)^2] with g(u)=(1−z)^2(2+z)/2.
The double-occupancy estimate of Lemma S10 and the weight ratio of
Lemma S12 are used as stated.

## Enclosure and replay

Combining the estimates gives p Q I ≤ (6Az²/M(u)+pK) J_E + C L.
Consequently J_E/200+L ≥ δ I, with
δ = pQ / max{200(6Az²/M(u)+pK), C}.
The smooth bound has coefficient 9/10−δ. Theorem S17 and its proof
extend a bound with this positive coefficient to general fixed-N laws.
Conversion to atomic units gives C_LO ≤ (9/10−δ)(4π/3)^(1/3).

The verifier computes all coefficients as rationals. It encloses π
with alternating arctangent sums in Machin's identity and compares
positive cubes with integer arithmetic. It checks strict improvement
over the preprint's bound with normalized subtraction 3e-23 by using
the lower enclosure of π for that comparison. It uses the upper
enclosure to produce the new endpoint, rounded upward to 40 decimal
places, and checks that it strictly improves the upper endpoint of PR #244474. It requires only Python's standard library. The finite
arithmetic is machine-checked by run.py, and the analytic refinement
above is supplied for human review.

The no-network sandbox reproduced the interval in 2 seconds on compute-01, job 832.

The symmetric-weight checker passed the official compute-01 sandbox in job 950 (1 second).
