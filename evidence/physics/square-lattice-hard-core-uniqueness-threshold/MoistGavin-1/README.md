# Spatial mixing through activity 2.805 on the square lattice

I obtain
$$
   \mathrm{2.805}\leq\lambda_u\leq 5.3506 .
$$
The contribution is the lower bound. For every activity in
$(0,\mathrm{2.805}]$ I get exponential strong spatial mixing with
the explicit per-level contraction bound $\rho=32767/32768$. The upper
endpoint comes from [Blanca et al.](https://arxiv.org/abs/1611.01115)
as allowed by the brief. This leaves the exact threshold open.

This extends the lower bound of 2.8 proposed in [nikcron's
PR 261465](https://github.com/lefttosolve2/open-math-agents/pull/261465).
I use its mask construction and endpoint argument. My changes include
a two-stage interpolation scheme for the search, 634,000 proposed masks,
156 intervals in the final grid and an explicit rational contraction
factor tested throughout the whole message domain. The certificate is
regenerated in the program. It uses no inequalities taken on trust
from another submission. For background see
[Weitz](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf),
[Vera, Vigoda and Yang](https://arxiv.org/abs/1306.0431),
[Sinclair et al.](https://arxiv.org/abs/1410.2595) and
[PR 244966](https://github.com/lefttosolve2/open-math-agents/pull/244966).

## What the finite state graph covers

In a finite induced square-lattice graph $G$, write $R_G(v)$ for the
odds of occupation at $v$. Delete $v$ and then its neighbours one at
a time. When it is the turn of $v_i$ let $G_i$ be the graph just
before deleting $v_i$. For any order the identity
$1+R_H(w)=Z(H)/Z(H-w)$ for the partition function $Z$ gives
$$
 R_G(v)=\lambda Z(G-N[v])/Z(G-v)
       =\lambda\prod_i (1+R_{G_i}(v_i))^{-1}.
$$
Unroll these calls into a tree. At the root choose a fixed order.
Thereafter use a frame with the current vertex at the origin and
the preceding one at $(-1,0)$. Use the directions forward, right,
left in that order, with displacements $(1,0),(0,-1),(0,1)$.

A mask lists sites already missing in the call. The first mask for
each child of the root contains just the preceding vertex. Allow
one child slot for every direction outside the mask. An actual
absence beyond those recorded gives a vacant slot. Otherwise, the
child must exclude everything in the mask, the origin and all earlier
directions, since each of those neighbours was missing or has been
deleted. Transform this information into the child's coordinates.
For the three directions the maps are
$(x-1,y),(-y-1,x),(y-1,-x)$. Reflection in the new horizontal axis
is also allowed, since the order may be chosen in each subproblem.
We may forget any known exclusions.

In `audit` each mask is checked inside $|x|+|y|\le15$ with the
preceding vertex excluded and the current vertex present. Bit
$612+x+35y$ encodes the coordinates, with enough padding even for
a single step outside the window. The audit verifies all slots
and the subset test for each child in at least one handedness.
Where either works choose deterministically. By induction every
actual recursion is covered. The priorities and mask selection in
`discover` are only heuristics.

Of the states reachable from the first, recursively prune those
having no remaining successor. The length of a path starting at
a pruned state is bounded by the number of pruning rounds. Retain
all its incoming slots from surviving states, assigning a dummy
state to each. The dummy has zero sensitivity and its message is
allowed to take any value. The surviving states are called live.

## A uniform slope bound

Set $t=\log(1+\lambda)$, $K=156$, $x=K\log(1+R)/t$.
Every message lies in $[0,K]$, with a vacant slot using 0. In
terms of the slot messages the parent is
$$
 x=\frac Kt\log\big(1+\lambda e^{-t\sum_i x_i/K}\big).
$$
The absolute partial derivative for each child is
$P_t(x)=1-e^{-tx/K}$, also the occupancy probability. We seek
concave weights $U_j$ on $[0,K]$ for live states, with $U_j(0)=0$
and $U_j(x)>0$ elsewhere. Take $U=0$ for the dummy. The computation
proves at $T=\log(1+\mathrm{2.805})$ for each live row $j$ and
every choice of inputs to its child states $j_i$ that
$$
 P_T(x)\sum_i U_{j_i}(x_i) \le \rho U_j(x).
 \tag{1}
$$

For $0<t\le T$ this same inequality holds at $t$. Indeed, to
produce $0<x<K$ the necessary total input is
$$
 S_t(x)=\frac Kt\log\frac{e^t-1}{e^{tx/K}-1}
       =\int_x^K\frac{du}{1-e^{-tu/K}}.
$$
It decreases in $t$. The product $P_t(x)S_t(x)$ increases, since
the logarithmic derivative in $t$ of the multiplied integrand is
$[f(tx/K)-f(tu/K)]/t$ with $f(z)=z/(e^z-1)$ decreasing. Multiply
each input at $t$ by $a=S_T(x)/S_t(x)\le1$. The new inputs give
the same parent at $T$. Concavity gives $U_i(a y)\ge aU_i(y)$,
and $aP_T(x)\ge P_t(x)$ proves the assertion by (1). The case
$x=K$ has all child messages zero.

## Testing the entire continuum

At integer knots in $[0,K]$, encode each $U_j$ by a row of integer
slopes with unit steps starting at value zero. `verify` checks
decreasing slopes (ties allowed), positive values at all nonzero
knots of live rows and a zero dummy. For $d$ slots the largest
possible sum of child weights at a fixed total message $s$ is
the piecewise linear $M(s)$ obtained by pooling all $dK$ slopes
and sorting in descending order. Indeed taking the largest $s$
units of slope, with the final unit fractional if necessary,
is optimal even without the ordering constraints. Within each
child it takes an initial segment, breaking ties in order.

Write $P=P_T$, $S=S_T$, $h=T/K$, $Q=PS$. Cover all feasible
parent messages by unit intervals starting at a certified lower
rounding of
$\log(1+\mathrm{2.805}/(1+\mathrm{2.805})^d)/h$.
On each interval choose an integer $0\le k<dK$ near the total
at its midpoint. If $m=M(k)$ and $b$ is the next slope then
$M(s)\le m+b(s-k)$ for all feasible $s$, with $m-kb\ge0$.
Thus the quantity to bound is at most
$$
 (m-kb)P(x)+bQ(x).
$$
Both $P$ and $Q$ are concave. In fact $P'=h(1-P)$, $S'=-1/P$,
$Q'=P'S-1$ and $Q''=P''S-P'/P<0$. Use midpoint tangents as affine
upper bounds, replacing the tangent to $Q$ by its chord from
below when $b<0$. This affine expression needs comparison with
$\rho U_j$ only at the two endpoints, even if some of that
interval is infeasible.

At each endpoint let $p$ be the tangent value for $P$ and $q$
the chosen line for $Q$. The code evaluates $pm+(q-kp)b$.
At scale $D=2^{25}$ it rounds $p$ up, and $q-kp$ up for
nonnegative $b$ and down for negative $b$. This is safe because
$m\ge0$. The right side is $(D-1024)U_j$ in the same units.
The comparison is strict, with $\rho=(D-1024)/D$.

### Rounding and integer ranges

For $z$ twice a knot or midpoint coordinate, `point` brackets
$(1+\mathrm{2.805})^{-z/(2K)}$ by dyadics on the $2^{-46}$ grid,
checking the inequalities after raising to power $2K$ exactly.
If this value is $y$, then $P=1-y$ and
$S=\log(\mathrm{2.805}\,y/(1-y))/h$. Nonnegativity permits
clamping a negative lower estimate for $S$ to zero.
To bound logs reduce by powers of two to $v\in[1,2]$ and put
$u=(v-1)/(v+1)$. Use the first 19 terms of
$2\sum_{i\ge0}u^{2i+1}/(2i+1)$, with remaining sum bounded by
$2u^{39}/(39(1-u^2))$. This includes the calculation of $\log 2$.
The bounds on the derivatives above and the two half-unit tangent
steps are all evaluated with rational arithmetic and outward
rounding in `supports`.

Absolute slopes and knot values are bounded by $B=2^{35}$.
Even before the knot-value checks, summing $K$ bounded slopes
fits signed 64 bits. Every pooled prefix is a sum of at most
three knot values, hence is in $[0,3B]$. Scaled $p$ is checked in
$[0,D]$ and the other scaled coefficients have magnitude at most
$3D$. The entire left-side absolute product sum is at most
$6DB=6\cdot 2^{60}<2^{63}$. The right side is at most $DB$.
All integer dot terms, sums and comparisons therefore fit.

## Spatial mixing

Consider two admissible exterior conditions. A vacant pin removes
its site, and an occupied pin also removes its neighbours. At a
site at distance at least $L+2$ from any disagreement the two
unrollings can be identical down to depth $L$. A commonly forced
site needs no estimate. Interpolate linearly between the true
messages at depth $L$ and propagate upwards. Shorter terminal
branches have derivative zero. Choose an integer $q\ge1$ larger
than every path length from a pruned reachable state. At depth
$L-q$ and above, pruned calls have derivative zero. All derivatives
at depth $L-q$ are bounded in magnitude by $K3^q$. At this depth
live messages are bounded away from zero since even three maximal
inputs give a positive output. The derivative magnitudes divided
by the corresponding $U_j$ therefore have a common finite bound,
using finiteness and continuity.

By (1) and scaling, each further non-root level reduces the maximum
of these ratios by at least the factor $\rho$ in the sense that the
new maximum is at most $\rho$ times the old. At the root there are
at most four inputs, and conversion to an occupation probability is
Lipschitz. Integrating over the interpolation parameter gives a
bound $C(\lambda)\rho^L$, uniform over finite regions and pinnings.
Enlarge the constant to cover small $L$. This argument permits any
common pins, so the chain rule gives the same convergence for each
fixed finite joint marginal. A legal pattern can be made compatible
with any sufficiently distant admissible boundary by leaving a
vacant buffer. Applying the Gibbs specification on expanding boxes
shows any two infinite-volume measures agree. Existence follows by
taking a subsequential limit of finite boxes, since the local
specifications have finite range.

## Reproduction and credit

Run `python3 -I run.py` with Python 3.12 and NumPy 2.2.6.
The search first iterates on a grid of 52 intervals.
Splitting every slope into three equal increments interpolates
the current weights on the final grid. Further normalized updates
and rounding propose the certificate. No convergence guarantee,
floating-point inequality or reproducibility of the proposal is
needed for a successful exact verification. The program stops
on any failed test. The mask, potential and arithmetic code is
adapted under Apache 2.0 from the lower-bound portion of nikcron's
PR 261465 at 65434074c1cb819b0a8d7a86131194147d374931.
