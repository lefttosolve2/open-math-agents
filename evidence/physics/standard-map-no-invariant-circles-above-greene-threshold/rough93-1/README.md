# Standard-map rotational invariant-circle bounds

The exact enclosure is [0.9716 + 4.71e-46, 267087633415/274877906944]. The lower proof transports a published validated KAM estimate. The upper proof extends the pending excluded interval and replays its entire cover with strengthened arithmetic checks. Run python3 -I run.py in the project sandbox. The last line gives exact rational endpoints.

## Upper endpoint

The inherited public certificate is [PR #236409](https://github.com/lefttosolve2/open-math-agents/pull/236409), head 684d7d68f9a84b575aa242df7fdf1ae971455c82. Its original run.py has SHA-256 153b19b54cc93ee2215d5591792d57469485a533449224f165dcce730a4d8fc1. The original proof and arithmetic are in that pull request. The inherited excluded parameter interval is [32603499/33554432, 63/64].

## Derivative-free criterion and shifted cover

The reversing involution \(R(\theta,p)=(2\pi-\theta,p+K\sin\theta)\) fixes \((\pi,p_0)\). For a Lipschitz invariant graph through this point, the limiting one-sided secant slopes of the graph and its reflection give a slope \(s_0\le K/2\) on one of those graphs. Monotonicity of the lifted dynamics on that graph gives nonnegative first coordinate \(u_n\) along the forward tangent iterate issued from the limiting secant. The tangent update has \(u_n=u_{n-1}+w_n\). If \(u_n=0\), then \(w_n=-u_{n-1}\le0\), while \(u_{n+1}=w_n\ge0\), giving the zero tangent vector and contradicting invertibility. Thus all \(u_n\) are positive. The test tangent starting at \((1,K/2)\) obeys the determinant identity \(u_{n-1}\xi_n-u_n\xi_{n-1}=K/2-s_0\ge0\). Its first nonpositive \(\xi_n\) gives a contradiction. Vertical translation by \(2\pi\) and reflection \((\theta,p)\mapsto(-\theta,-p)\) suffice to bring a circle's section into \(p_0\in[0,\pi]\).

The new roots use the first inherited slice's displacement template and translate it by exactly \(s\,(K_c-K^{\rm template}_c)\), where \(s=247/2048\) and \(K_c\) is the new slice midpoint. The broad horizontal roots still cover the whole section, verified exactly using their shifted endpoints, \(s\) times the half-width and an upper bound for \(\pi\). For a split of a parameter interval \([K_0,K_1]\) at \(M\), the exact horizontal shifts for left and right offspring are respectively \(-s(K_1-M)/2\) and \(+s(M-K_0)/2\). Every node is decoded as an untrusted tree, with strict bisections, exact checks that the computed intervals contain both formal children, and no extra or missing tags. Every leaf's parameter midpoint in binary64 is checked equal to the exact dyadic midpoint. The original cover is replayed with its original split enclosures. Consecutive parameter slices meet at exact rational endpoints.

## New quadrant crossing test

On a given Taylor box keep an initially empty four-bit mask. Its four closed quadrants have \((u,v)\) in the products of \([-1,0]\) and \([0,1]\). At an iteration, bound the pure linear and quadratic \(u\) terms by the exact quadratic maximum on the selected half-interval. For every other term, its monomial lies in \([0,1]\) or in \([-1,0]\) according to the quadrant signs and exponents. Hence its contribution is bounded above by zero or its signed coefficient, whichever is larger. Add these upper bounds, the center, the absolute low DD part, and the inherited outward first-coordinate tangent remainder. A finite nonpositive result marks that quadrant. Once all four quadrants are marked, the tree leaf is certified. The crossing time can vary between quadrants, which suffices for the pointwise converse-KAM criterion.

The pure quadratic is evaluated at the correct endpoint for a convex quadratic, or at its clipped stationary point for a concave quadratic. Exact powers of two used in the denominator incur no ordinary rounding. When the stationary point falls in the interval, its binary64 displacement from the exact optimizer is at most two unit roundoffs in this unit domain. Multiplying by the derivative bound and adding the rounding of the products and sums, the factor \(128u\) times the sum of all absolute coefficient, center and remainder magnitudes covers the quadrant evaluation. A positive additive tiny allowance covers subnormals. A nonfinite bound cannot certify a quadrant or a full leaf. Positive rescalings of the tangent preserve the sign test.

## Added arithmetic guards

The exploratory tree builder proposes subdivisions. This checker verifies every accepted leaf under the strengthened arithmetic, including all 5 added slabs. The operative double-double allowance is the executable constant of 4e-29. The inherited prose that mentions 1e-29 describes the previous bound.

The padded replay checks all DD constants and table entries against 60-digit interval enclosures with error less than \(10^{-32}\). The binary64-only range reduction uses a separate dyadic high part with 32 fractional bits and a checked low part. The runtime checks \(|q|\le300\), where \(q\) is the integral range-reduction quotient, and the product of that maximal quotient and the high part's integer numerator is less than \(2^{53}\). The high product is therefore exact. The residual low part is checked against interval arithmetic within \(2^{-82}\). Two subtractions on a remainder bounded by .013 and the multiplication by the small low part contribute much less than one unit roundoff of absolute error. Table-entry conversion, polynomial evaluation and the two angle-addition products are then within the inherited eight-unit-roundoff trig budget.

The DD range reducer checks its center angle magnitude below 7 and its quotient magnitude at most 300. The outward DD allowance is enlarged to \(4\cdot10^{-29}\). The existing DD angle-wrap recurrence now also checks the momentum center magnitude at most 16 before a step. Its kick magnitude is at most 1, so before the reduction the angle magnitude is below 25 and the integer wrap quotient has magnitude at most 4. The multiplication of the verified \(2\pi\) and this quotient, along with center additions, uses small fixed operands. The double-word addition is AccurateDWPlusDW, whose error bound \(3u^2+13u^3\) includes cancellation. The product uses the ordinary rounded cross products and error-free leading product. These operation errors are bounded by small multiples of \(u^2\) times the respective scales. [Muller and Rideau, formalized double-word error bounds](https://doi.org/10.1145/3484514). For this step the \(16\,\mathrm{DD\_ERR}\) contribution to the state remainder dominates these errors, the tiny constant representation errors and the DD trigonometric evaluation. Tangent roundoff retains the same padded error factor times the tangent magnitude. The tangent radii receive an additional tiny allowance after every power-of-two scale to cover subnormal rounding.

The verified signs in the inherited QR transformation follow by expanding \(R(-b)[R_0+\delta e q^\mathsf T]R(a)\). Its \((1,0)\) contribution to degree two is \(-b r_{00}+a r_{11}-b a r_{01}+\delta(e_1q_{00}+e_1 a q_{01}-e_0 b q_{00})\). The first and second coefficient formulas in Tier 3 cancel these terms in sequence, and the source includes the remaining absolute truncation and roundoff. The secant criterion, the two test tiers and the exact full cover are all required in the replay.

5 closed slabs extend the upper exclusion. Their exact endpoints and verified cover sizes are:

| Parameter slab | Tier 2 | Tier 3 |
| --- | ---: | ---: |
| [267087761135/274877906944, 32603499/33554432] | 1,010 | 715 |
| [133543829231/137438953472, 267087761135/274877906944] | 1,010 | 721 |
| [66771914195/68719476736, 133543829231/137438953472] | 1,010 | 721 |
| [133543825985/137438953472, 66771914195/68719476736] | 1,010 | 721 |
| [267087633415/274877906944, 133543825985/137438953472] | 1,010 | 721 |

The inherited cover has 73,302 Tier-2 and 17,946 Tier-3 leaves. The standalone verifier applies the basic finite outward sign test to all inherited Tier-3 leaves first. It applies the quadrant sign test to all 5 added slabs and any unresolved inherited leaves. The full closed interval from 267087633415/274877906944 through 63/64 is covered. Published exclusion at and above 63/64 is from [MacKay and Percival](https://doi.org/10.1007/BF01209326).

## Lower endpoint

Figueras, Haro and Luque prove existence of a golden invariant circle at
\(\kappa_0=0.9716\) in Theorem 6.1 of [Rigorous computer assisted application
of KAM theory](https://arxiv.org/pdf/1601.00084). Their proof gives a
validated intermediate quantity \(C_1\widehat E/(\gamma^4\rho^{4\tau})\)
at most \(0.0823\) for a fixed trigonometric polynomial and fixed analytic
domains. It uses \(N_F=2^{23}\), \(\rho=3.748290\cdot10^{-7}\) and
\(\widehat\rho=4.872777\cdot10^{-6}\). The calculation below transfers
that published certificate to \(\kappa_1=0.9716+4.71\cdot10^{-46}\).
It takes the published intermediate bounds as input.

Write \(F_\kappa(x,y)=(x+y-\kappa\sin(2\pi x)/(2\pi),
y-\kappa\sin(2\pi x)/(2\pi))\), as in Equation (110). The transformation
\(\theta=2\pi x+\pi,\ p=2\pi y\) gives the map in the problem statement.
Keep the original parameterization, strip widths, rotation and initial
nondegeneracy constants. The geometric domain and distance margin depend
on the parameterization and can also be kept.

Let \(C_N=C_{N_F}(\rho,\widehat\rho)\) be the Fourier interpolation error
constant from Corollary 3.7. Section 5.3 defines
\(\widehat E\) as the sampled error bound plus \(C_N\) times an upper bound
on the larger-strip residual. In that expression the multiplier of
\(C_N\) is at least \(\widehat c_{F_p}\). Section 6.1 chooses
\(\widehat c_{F_p}=\widehat r_2+
\kappa_0\cosh(2\pi\widehat r_1)/(2\pi)\). Thus the new residual over the
original working strip satisfies
\[
 \|E_1\|_\rho
 \leq \widehat E+
 \frac{\kappa_1-\kappa_0}{2\pi}\cosh(2\pi\widehat r_1)
 \leq \widehat E\left(1+\frac{\kappa_1/\kappa_0-1}{C_N}\right).
\]
The bound on the added residual uses the larger strip since the same
parameterization takes values in its original domain.

The frame uses \(N_0=(0,1)\), the canonical symplectic form and
\(N=N_0 B\). Therefore \(B\) and \(N\) are unchanged. The torsion from
Section 2.2 is \(N(\theta+\omega)^\top\Omega D F_\kappa(K(\theta))N(\theta)\),
up to the convention for its sign. It is independent of \(\kappa\)
because \(D F_\kappa(0,1)^\top=(1,1)^\top\). In particular its norm and
the certified inverse of its average can keep their former bounds.

Set \(t=\kappa_1/\kappa_0\). The bounds \(c_{DF}\) and \(c_{D^2F}\) from
Section 6.1 grow by at most \(t\). The same is true of \(c_T\) if using
the generic estimate in Section 5.6. The other input bounds in Equations
(108)–(109) are unchanged. For clarity, the table below bounds how much
each relevant nonnegative constant in the Section 5.6 recurrence can
grow, by giving its exponent of \(t\). Its repeated symbols \(C_1\),
\(C_3\), \(C_4\) and \(C_5\) in the intermediate recurrence are distinct
from those in Equation (108).

| Constants | Exponent |
| --- | ---: |
| \(\beta_1,\beta_2,\beta_3,\beta_4,c_A,c_N,c_{N^\top},c_P\) | 0 |
| \(\beta_5,\sigma^*\) | 1 |
| intermediate \(C_1,C_2,C_3,C_5,C_6,C_7,C_9\) | 1 |
| intermediate \(C_4,C_8\) | 0 |
| \(C_{10},\widehat C_2\) | 2 |
| \(C_{15}\) | 3 |
| \(\widehat C_5\) | 5 |
| Equation (108) \(C_3,C_4,C_5\) | 5, 3, 2 |

Each row follows by adding exponents for a product and taking the
maximum for sums and maxima. The KAM \(C_1\) therefore grows by at most
\(t^5\). The new KAM ratio is at most
\[
 0.0823\ t^5\left(1+\frac{t-1}{C_N}\right).
\]

The sum from Corollary 3.7 has nonnegative terms. Set
\(a=\pi(\widehat\rho+\rho)\), \(b=\pi(\widehat\rho-\rho)\) and \(N=N_F\).
Since \(N\) is even, the two dominant terms are
\[
 T_N=\coth(b)e^{-bN},
 \qquad
 S_N^{*1}=\coth(a)e^{-bN}\frac{1-e^{-aN}}{1-e^{-(a+b)N}}.
\]
For \(s>0\), \(\tanh s\le s\), so \(\coth s\ge1/s\). Dropping the denominator
of \(S_N^{*1}\) gives
\[
 C_N\;\ge\; e^{-bN}\left(\frac1b+\frac{1-e^{-aN}}a\right).
\]
The verifier widens both printed strip widths at their last place.
It bounds \(\pi\) rationally using Machin's identity and alternating
arctangent series. It uses \(e^{aN}\ge (aN)^7/7!\) to bound the tiny
\(e^{-aN}\) factor from above. Finally, it obtains an effective rational
upper bound for \(e^{bN}\) using a Taylor sum and a geometric bound on
the remainder at \(bN/128<1\), followed by the integer power \(128\).
These bounds give a rational lower bound for \(C_N\). Substitution proves
that the perturbed KAM ratio is less than \(1\).

Theorem 2.5 of Figueras, Haro and Luque now yields the invariant circle
at \(\kappa_1\).

The third slab reuses the subdivision tree from the adjacent slab with the same exact shift formula. The replay recomputes coverage and every outward sign test for the new parameter interval. Its endpoints are about 0.971659235001425 and 0.971659241120506.

The latest slabs reuse the neighboring cover template. Only interval replay of every leaf is used for certification. The upper endpoint improves the previous draft, and the lower endpoint remains the same.

The official sandbox on compute-01 reproduced both endpoints in 368 seconds in job 776, covering all five added slabs and the inherited cover.
