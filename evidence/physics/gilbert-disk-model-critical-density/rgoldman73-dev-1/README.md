# A sharper sufficient intensity for planar Gilbert percolation

This contribution proposes

\[
  0.7698\leq\lambda_c\leq2.0895
\]

for the planar Poisson Gilbert graph with connection distance one. Only the
upper endpoint is new. The lower endpoint rounds down Kong and Yeh's
\(4/(3\sqrt3)\), as permitted by the problem contract. Stronger lower
certificates are pending separately, including 0.83603 in PR 245911. This
does not determine the critical intensity.

The preceding upper certificate by AlAntonov, PR 254201, gives 2.092 on a
96/480 source/destination mesh. Here the resolutions are 144/720. The
verifier checks all 124,416 possible incoming triangles through their
62,352 reflection representatives, and all 18 nonconstant increasing
events on three outgoing bits. A split-limb integer Taylor calculation
replaces the long scalar recurrence for Poisson void probabilities. This
reduces the cost of constructing the exponential table. Caching the affine
geometry indices and mark-weight expressions also removes repeated array
work. Outgoing probability
levels use a finer integer scale, and successive binnings concentrate work
on the unresolved types. All final acceptance inequalities use integers.

## Sources and scope

The three-neighbour exploration, marked admission rule, geometric table,
and CDF integration are adapted from the following Apache-2.0 contributions:

* AlAntonov, [PR 254201](https://github.com/lefttosolve2/open-math-agents/pull/254201),
  commit `c62f09bb669f9f5c60f632fc53c65e2883c1bddf`;
* jiyongparkphysics, [PR 250270](https://github.com/lefttosolve2/open-math-agents/pull/250270),
  commit `e429accaf1b907aedc6301cfe53267b088bea891`;
* thomasharvey94, [PR 241947](https://github.com/lefttosolve2/open-math-agents/pull/241947),
  including the upper-bound argument in its README at commit
  `a286a89ea126ba3872ca21f57d6fd1518e2d2b70`.

Their earlier fresh-cell construction credits
[PR 241188](https://github.com/lefttosolve2/open-math-agents/pull/241188).
The smallest certified joint excess is 8123/100000000000. In particular,
product parameter 0.50000001 is allowed by the coupling estimate below.

The new endpoint, larger finite verification, split-limb exponential table,
and independent audits were developed with Codex for rgoldman73-dev.
The exact deployment model identifier is not exposed; the agent is Codex
in the GPT-6 family. Human mathematical review remains necessary.

## From the finite comparison to an infinite component

Use the Voronoi hexagons of the triangular lattice of spacing
\(d=137/200\). Their diameter \(2d/\sqrt3<1\), so every cell's Poisson
points form a clique. Independently mark every point uniformly from
\(\{1,\ldots,24\}\). Marks restrict the exploration, not physical links.
Poisson processes in different cells are independent.

The incoming state of a reached cell is a known marked subset \(D\)
together with the information that its process hits \(D\). Defer revealing
the rest of this process until the cell is processed. For each fresh
neighbour, choose an occupied source triangle with largest certified
outgoing success probability, breaking ties by triangle index. Its
geometric and marked mask defines the neighbour's incoming set. Every
point in this set is within distance one of the chosen source point.

Process reached cells in breadth-first order. Each processed parent marks
all of its untested neighbours as tested, including physical failures and
physical successes discarded by the coupling. Its child, the parent, and
the two common triangular-lattice neighbours have therefore all been
tested before the child is processed. The child's fresh directions lie
among the remaining three consecutive directions. With fewer than three
fresh neighbours, project the three-bit comparison to those coordinates.

For every incoming type and each of the 18 nonconstant increasing events
\(A\subset\{0,1\}^3\), the program verifies

\[
 J_A-\frac{|A|}{8}P_D>0,
 \qquad J_A=\Pr(D\text{ is hit},Y\in A),\quad
 P_D=\Pr(D\text{ is hit}),
\]

where \(Y\) is a vector of outgoing auxiliary success bits, each no more
likely than the corresponding physical hit. The incoming probability is
strictly positive. A joint margin \(\eta>0\) is also a lower bound for the
conditional margin, since \(P_D\leq1\). There are finitely many types and
events. Increasing the parameter of three independent Bernoulli bits from
1/2 to \(1/2+\delta\) changes any event probability by at most
\(3\delta\), using common uniforms. Thus one fixed \(\delta>0\), smaller
than one third of the smallest certified margin, works for every type.

Conditional on the source configuration, common uniforms couple the
auxiliary probabilities below the physical hit probabilities. Hence the
physical three-bit law dominates the verified auxiliary law. The finite
Strassen theorem then couples the physical three-bit law above
product Bernoulli\((1/2+\delta)\). Draw the comparison bits conditional
only on the physical hit bits and the known incoming type, using fresh
auxiliary randomness. Conditional on the revealed source configuration
and its destination hit bits, the different destinations remain
independent marked Poisson processes conditioned on their prescribed
tests. The coupling discloses no further information about their points.
Consequently every retained destination has exactly the incoming law used
in the next verification. Before each source is revealed, its comparison
block has the same product law conditional on the exploration history.
Induction therefore constructs the usual independent site exploration.

For initialization, condition the root cell to contain a source point of
a fixed positive-area type for each of its six directions, and condition
each corresponding neighbouring incoming set to be hit. This has positive
probability. The added Palm origin connects to the root points because
the cell is a clique. Independent triangular site percolation at
\(p>1/2\) survives with positive probability, also with the root and its
first neighbours forced open. Its infinite cluster embeds in the Gilbert
component. Hence the verified intensity is an upper bound on \(\lambda_c\).

References for these two standard implications are
[Lindvall, On Strassen's theorem on stochastic domination](https://doi.org/10.1214/ECP.v4-1005)
and [Beffara and Duminil-Copin, Planar percolation](https://www.ihes.fr/~duminil/publi/2013lecture_notes_percolation.pdf).
The lower endpoint uses
[Kong and Yeh, final version, 2007](https://arxiv.org/abs/math/0610751v3).
Their earlier superseded numerical claim is not used.

## The geometric and marked masks

Each of the six hexagonal sectors is subdivided into \(k^2\) source
triangles and \(m^2\) destination triangles, with \(k=144,m=720\).
Use the oblique basis of two adjacent hexagon vertices. In coordinates
scaled by \(3m\), physical squared distance is

\[
 \frac{d^2}{27m^2}(x^2+xy+y^2).
\]

A fine triangle belongs to a source triangle's geometric mask precisely
when every one of the nine vertex pairs has distance at most one. This
checks every point pair: each difference is a convex combination of
vertex differences, and the unit disk is convex. For a fine triangle with
orientation \(t\in\{-1,1\}\), its vertex offsets are
\(t(-1,-1),t(2,-1),t(-1,2)\). The largest squared oblique norm from a
source vertex at displacement \((x,y)\) is

\[
 x^2+xy+y^2+3+3\max(tx,ty,-t(x+y)).
\]

The checker evaluates this integer expression for all three source
vertices. The coarse triangle circumradius is \(r=d/(3k)\). Centre
distance at most \(1-2r\) guarantees every pair is in range. Centre
distance above \(1+r\) rules out any qualifying fine triangle: every
destination point is farther than one from the source centre, which
itself belongs to the source triangle. These two exact shortcuts avoid
unnecessary boundary tests.

The admission rule keeps a source-dependent number of the 24 marks in
each destination coarse triangle. In `masks`, `count` is the exact number
of qualifying fine triangles in that coarse triangle. Write \(n=3k\),
\(t=2x+y\), and \(t_p\) for the parent triangle's lateral coordinate.
With \(f=\sum\mathrm{count}/(6m^2)-65/100\), set

\[
 C=\lfloor(859+1124f+160f^2)n^2\rfloor,
 \qquad c=(1000y+106|t|)n+63t_pt.
\]

The number of admitted marks is the integer

\[
 w=\operatorname{clip}_{[1,24]}
 \left\lfloor24\frac{10^6n^2-4113(c-C)}{10^6n^2}\right\rfloor.
\]

The table indices are affine functions of parent and destination centres.
The verifier caches the destination part and subtracts the parent offset.
It likewise caches the parent-independent mark numerator; the remaining
terms are a scalar offset and a scalar times the destination lateral
coordinate. These are algebraic rearrangements of the displayed formula,
with a uniform bound on every intermediate.

All these operations are exact. Their parameters need not be optimal;
the program verifies the resulting masks. Reflection
\((x,y)\mapsto(-x-y,y)\) preserves the incoming direction, the cost and
the marked masks, and exchanges the two lateral outgoing coordinates.
Every increasing event is tested, so one representative per reflected
pair suffices. Rotations permute the six mesh sectors. Every source type
and every direction is therefore covered.

## Computing the three-bit law

For each possible source triangle, its mask volume gives a lower bound on
the outgoing hit probability. The code evaluates \(1-e^{-x}\) by exact
rational alternating Taylor bounds, using rational brackets for
\(\sqrt3\) whose squares are checked. It bins these lower probabilities
and replaces each bin by its smallest value, rounded downward on the
\(10^7\) scale. The maximum occupied level in each direction gives three
auxiliary success probabilities no larger than the physical ones.

For thresholds \(t\), let \(S_t\) contain the source triangles whose
levels are at most the respective thresholds in all three directions,
including all their marks. Independence of Poisson counts gives exactly

\[
 \Pr(L\leq t,D\text{ hit})
 =e^{-\lambda|H\setminus S_t|}
  -e^{-\lambda(|H\setminus S_t|+|D\cap S_t|)}.
\]

Here volume is area times normalized mark measure. All volumes are
integer multiples of one fine triangle of one mark. Three-dimensional
prefix sums calculate the two integers in the formula. Integrating this
CDF against the nonnegative differences of probability levels gives
joint required-failure probabilities. Choosing the last CDF entry leaves
a coordinate unrestricted. Inclusion-exclusion then yields the eight
exact-pattern masses. `upsets` enumerates all 20 increasing events,
including the empty and full events; only the other 18 require tests.

Different binnings can certify different events or types because each
binning is a lower comparison for the same physical law. The verifier
retains the strongest certified margin for every type/event pair and
requires all of them to be strictly positive.

## Directed integer exponential table and error bounds

There are \(N=6m^2\cdot24\) equal mark-area atoms in a cell. Write
\(a=\lambda\sqrt3d^2/2<1\). A table entry must enclose
\(e^{-at/N}\), \(0\leq t\leq N\). Let \(F=2^{46}\). Exact rational
bounds give integers \(A_-\leq Fa\leq A_+\) with
\(A_+-A_-\leq2\). Form \(x=\lfloor tA_-/N\rfloor\), so
\(0\leq at/N-x/F<3/F\).

Starting at \(y=F\), for \(j=18,17,\ldots,1\) compute

\[
 y\leftarrow F-\left\lfloor\frac{xy}{Fj}\right\rfloor.
\]

Compare this with the exact Horner recurrence at the true argument
\(at/N\), which evaluates the degree-18 Taylor polynomial for
\(e^{-at/N}\). Every exact intermediate lies in [0,1]. In fixed-point
units, the error for a step is at most \((E+3)/j+1\). Induction gives
\(E\leq5\) for \(j\geq2\), and \(E\leq9\) after \(j=1\).
The alternating-series remainder is at most \(1/19!<1/F\), which the
program checks. Therefore \((y-16)/F\) and \((y+16)/F\) enclose the
desired exponential with margin to spare.

Products of two 46-bit integers are split into 23-bit limbs. For
\(u=u_hB+u_l\), \(v=v_hB+v_l\), \(B=2^{23}\), the identity

\[
 \left\lfloor\frac{uv}{B^2}\right\rfloor
 =u_hv_h+
 \left\lfloor\frac{u_hv_l+u_lv_h+\lfloor u_lv_l/B\rfloor}{B}\right\rfloor
\]

computes the quotient with no overflowing intermediate. Rescaling to
\(M=10^{11}\) similarly splits the integer, and works with negative
integers by floor division, allowing an exact ceiling via negation.
For the argument, compute
\(t\lfloor A_-/N\rfloor+\lfloor t(A_-\bmod N)/N\rfloor\), whose
largest product is below \(N^2<2^{63}\). Explicit guards cover these and
all other products. Every generated table interval is checked to have
width at most two units on the \(M\) scale.

A difference of lower table entries has absolute CDF error at most two
units. Each of at most three positive contractions adds less than one
unit by downward division. Each pattern mass uses at most eight moments,
so 40 units bound its error. Both the direct event and its complement
provide lower bounds on its signed margin; the comparison also allocates
two units for the incoming probability. The program tests the resulting
integer inequalities, rather than trusting printed decimals.

NumPy's weighted histograms accumulate nonnegative integers with total
below \(2^{53}\), so the binary64 products and sums are exact integers.
All other vector calculations use bounded signed 64-bit integers. The
dot-product bound `PROB*MASS < 2**63`, geometric bounds, mark bounds and
probability comparison bounds are checked explicitly. No sampling,
floating-point exponential, numerical eigensolver or network access is
used by the certificate.

Run `python3 -I run.py` with Python 3.12 and NumPy. Assertions must be
enabled. The final line is the exact rational interval. Native execution,
the independent finite audits and the unavailable local Linux sandbox
are distinguished in the pull request's validation record. A successful
interval comparison alone is not a review of the probability proof above.
