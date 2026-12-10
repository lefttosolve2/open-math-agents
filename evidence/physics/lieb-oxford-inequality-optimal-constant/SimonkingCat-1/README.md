# A fixed-charge and lens bound for the Lieb–Oxford constant

The enclosure is [1.4442, 1.45079275861482267349324745185957].
The lower endpoint is the known BCC bound allowed by the problem.
The upper endpoint improves the subtraction from the ion-sphere coefficient in
[Pálsson, arXiv:2612.12980v1](https://arxiv.org/html/2612.12980v1)
by a factor greater than 65,000. The absolute reduction of the upper
endpoint is about 3.15e-18 in atomic units.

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

Set h = 1/10000 and s = u+h. From the proof of Lemma S9,
Δ(t)/t^(2/3) is nondecreasing, so Δ(t) ≥ Δ(s) for s ≤ t < 1.
The averaging weight is (3/8)(t^(-4/3)−1) ≥ (1−t)/2 by convexity.
Integrating on [s,1] gives Δ(s) ≤ 4 J_E/(1−s)^2.

The second-difference argument of Lemma S9 applies with step h, since
s−h=u and s+h<1. The identity B″(t)=−(2/9)A_4(t) and monotonicity of A_4 give
2B(s)−B(s−h)−B(s+h) ≤ (2/9)h² A_4(u).
For t^(2/3) its corresponding second difference is at least
(2/9)h²(s+h)^(-4/3), by integrating minus the second derivative
against the nonnegative triangular weight on [s−h,s+h].
Use B(t) ≤ I t^(2/3) at the endpoints and B(s) = I s^(2/3)−Δ(s).
A tangent bound gives A_4(u) ≥ Q I−K J_E, with
Q = 1+(4/3)(1−s−h) and K = 36/[h²(1−s)²].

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
enclosure to produce the new endpoint, rounded upward to 32 decimal
places. It requires only Python's standard library. The finite
arithmetic is machine-checked by run.py, and the analytic refinement
above is supplied for human review.
