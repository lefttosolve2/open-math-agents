# A selective twelfth taboo site for cubic self-avoiding walks

With directed first steps on the simple cubic lattice I obtain
$$
    4.641076\le\mu_3\le 5 .
$$
The new contribution is the lower endpoint. The upper endpoint
is the one-sided convention from the brief, since a walk has at
most five choices after its first step. The exact value remains open.

I extend the turn-weighted loop-erasure method in
[PR 234132](https://github.com/lefttosolve2/open-math-agents/pull/234132),
[PR 250435](https://github.com/lefttosolve2/open-math-agents/pull/250435)
and [PR 257069](https://github.com/lefttosolve2/open-math-agents/pull/257069).
The last of these reports a computed 4.640853. My main change is
to remember additional sites selected by Euclidean distance inside
one taxicab shell. I also compact the graph arrays, bracket the
Gauss nodes using exact polynomial signs, use explicit products for
twelfth powers and enlarge error allowances. The lower-bound code
is adapted under Apache 2.0 from theopavlove at
e60cc923ebbcd84fcfc4a80cca776b7e2ab7ca82, including the contributions
of laurilehtinen and rough93 in the earlier two submissions.
No previous numerical conclusion is an input.

## The walk comparison

Following [Hara, Slade and Sokal](https://arxiv.org/abs/hep-lat/9302003)
use chronological loop erasure. On the six signed axis directions
use a symmetric matrix $W$ with column indexed by the incoming
direction. Its entries are $a=79/400$ for continuing straight,
$b=321/1600$ for each perpendicular direction and zero for reversal.
The first step is uniform. Since $a+4b=1$, the total weight of
walks summed over all lengths diverges.

For a finite walk keep its starting vertex and take the step just
after the last visit there if it exists. Iterate the rule on the
remaining walk. The resulting path is self-avoiding. At each of
its vertices there is a possibly empty closed walk before the next
kept step or the end. This closed walk avoids all earlier kept
vertices. These data recover the original walk. At an intermediate
vertex with incoming direction $i$ and next step $e$, count the
transitions from $i$ through the closed walk and up to and including
the choice of $e$. Write $X^A(0)_{ei}$ for the total weight of these
possibilities avoiding a set $A$ of earlier vertices relative to the
current vertex. The empty loop contributes $W_{ei}$.

Removing taboo vertices from $A$ increases the sum weakly. At the
two ends we can bound all closed-walk weights by a constant, even
ignoring all taboo sites. Indeed the unrestricted return sums are
finite by the Green calculation below, and averaging the prior
direction over all six choices gives a uniform first step. The case
of just one kept vertex therefore has finite weight.

Let $c_n$ be the number of $n$-step self-avoiding walks from zero.
For each such path form a product of upper bounds $w$ on the
intermediate factors. If $S_n$ is the sum of these products, then
$\sum_{n\ge1} S_n$ diverges, so $\limsup S_n^{1/n}\ge1$.
We will produce a nonnegative matrix $T$ which sums the twelfth
powers of the bounds over allowed transitions. If $Tv\le L v$
with $v>0$, the sum of twelfth powers of the products is at most
$6 L^{n-1}\max v/\min v$, by induction starting after the first step.
Hölder's inequality gives
$$
 S_n^{12} \le c_n^{11}\,6L^{n-1}\max v/\min v.
$$
Hence $1\le\mu_3^{11}L$ using the defining limit. It suffices to
check $\ell^{11}L\le1$ to certify a proposed lower bound $\ell$.

## Selective memory

At a path tip store steps running backwards, in order from newest to
oldest. Their nonempty partial sums give the retained set $A$.
For each exit outside $A$ prepend its opposite direction, then keep
the longest prefix satisfying at least one rule below. Here $j$ is
the prefix length and $x$ its displacement.

1. $j\le11$.
2. $j+\|x\|_1\le14$.
3. $j=12$ and $\|x\|_2^2=6$.

The third rule keeps permutations and sign changes of $(2,1,1)$.
These are the nearest sites in Euclidean distance at taxicab
distance four. They would fail the second rule by two. In particular
the calculation can exclude returns to those sites without
paying for every history of budget 16. No retained prefix can be
longer than 13 since it excludes displacement zero. Induction shows
that every true walk is allowed and all recorded sites belong
to its true past. Lost information need never be recovered.

Normalize each axis by its first use, in order, flipping signs so
first use is positive. Signed permutations preserve the weights,
rules and taboo systems. Every unused signed axis choice has the
same normalized effect, so keep one representative with
multiplicity twice the number of unused axes. Used axes are tested
individually in both directions. For every nonempty state the
first backward step is now $+x$, hence incoming direction $-x$.
The empty state is used only to initialize the graph. The graph
has 1,975,497 nonempty states, compared with 1,627,116 in PR 257069.
The code checks the distinctness and nonzero displacement of all
stored partial sums.

## Unrestricted kernels

Write $D$ for the diagonal matrix with entries $e^{ik\cdot e}$.
Use Fourier coefficients with $e^{-ik\cdot x}$ and normalized Haar
measure on $[-\pi,\pi]^3$. Set $R=(D^{-1}-W)^{-1}$ and use $R(x)$
for its coefficients. The series $(I-DW)^{-1}D$ adds one initial
step in the incoming direction before summing the subsequent moves.
Thus, writing the signed unit vectors also as $i,e$, the weights
of nonempty paths displaced by $x$ and arriving in direction $e$,
and of paths of any length including a choice of next direction
$e$, respectively, are
$$
 Y(x)_{ei}=R(x+i)_{ei}-\delta_{ei}\mathbf 1_{x=0},\qquad
 X(x)_{ei}=R(x+i+e)_{ei}-\delta_{ei}\mathbf 1_{x=-e}.
$$
For the second identity the final chosen move is removed from
the displacement and the term with no transition is subtracted.

Here are the integrability details. Put $d=a-b$,
$c=1+d^2-b^2$ and $\Delta(k)=c-2d\cos k$ in one coordinate.
Removing the rank-one part $b\mathbf1\mathbf1^\top$ of $W$
gives a block inverse $H$ with the following block for each axis,
and a vector $h=H\mathbf1$.
$$
 H_k=\frac1{\Delta(k)}
 \begin{pmatrix}e^{ik}-d&-b\\-b&e^{-ik}-d\end{pmatrix},\qquad
 h_\pm(k)=\frac{e^{\pm ik}-a}{\Delta(k)} .
$$
Rank-one inversion and $a+4b=1$ give
$$
 R=H+\frac{b h h^\top}{\sum_j\phi(k_j)},\qquad
 \phi(k)=\frac{(1+a)(1-\cos k)}{3\Delta(k)} .
$$
The apparent singularity is integrable. To justify evaluating
the series on its boundary, first replace $W$ by $rW$, $0<r<1$.
The rank-one denominator becomes
$1-2rb\sum_j(\cos k_j-ra)/\Delta_r(k_j)$ with
$\Delta_r=1+r^2(d^2-b^2)-2rd\cos k$. This last denominator is
uniformly positive. At $k=0$ the rank-one denominator is
$(1-r)/(1-r(d-b))$. For $1/2\le r<1$ the derivative of
$(z-ra)/(1+r^2(d^2-b^2)-2rdz)$ in $z$ is
$(1-r^2 a^2)/\Delta_r^2$, uniformly positive. Thus the
rank-one denominator dominates a constant times
$1-r+\sum_j(1-\cos k_j)$. Dominated convergence in dimension three
and the nonnegative coefficient series prove the formulas and
finiteness of all required entries.

## Integrating the Green matrix

For the reciprocal sum use
$\int_0^\infty \exp(-u\sum_j\phi(k_j))\,du$.
Absolute integrability follows from the preceding bound. Each
coordinate now contributes a one-dimensional Fourier integral with
factor $g$ equal to $1$, a component of $h$, or a product of two
components. The rank-one term always has exactly two $h$ factors
overall. Nonzero entries of $H$ need only one coordinate.
Taboo displacements have taxicab length at most 13, since all
lie on one stored path. The program covers lengths through 14
and includes the two extra shifts of $R$ above. It uses signed
coordinate permutation symmetry of the Fourier formulas.

Use six-node Gauss–Legendre quadrature. The three positive roots of
$P_6$ are enclosed by disjoint dyadic brackets on a $2^{-108}$ grid
with opposite exact rational signs, and the negative roots follow by
symmetry. The weights are enclosed via $2/((1-z^2)P'_6(z)^2)$.
For panel length $l$, the error bound is
$l^{13}(6!)^4\sup|f^{(12)}|/(13(12!)^3)$.
Where complex disks of radius $r$ have modulus bound $B$, use
$12!B/r^{12}$ for that derivative.

* For $0\le u\le64$ use 128 panels. The derivative bound for the
  product of exact integrals is
  $[2(1+a)/(c-2|d|)]^{12}[(1+a)/(c-2|d|)]^2$
  by differentiation under the integral. At the quadrature nodes
  and for $H$, use 128 periodic trapezoid points per coordinate.
  With modulus at most $B$ on the edges of the strip of half-width
  $0.4$, aliasing of the Fourier modes gives error at most
  $2B/(\exp(128\cdot0.4)-1)$ for a normalized integral. This follows
  by shifting the contour and summing both geometric tails. There
  are no poles since $2|d|\cosh(0.4)<c$. The code bounds the edges
  by 32 intervals over a half period and symmetry, including the
  Fourier phase and the negative part of the real exponent.
* For $u\ge64$ put $u=64/y^2$, $k_j=y s_j$. The three Jacobians
  cancel $y^{-3}$ and leave a factor 128. Truncate each $s$ integral
  to $[-\pi,\pi]$. On the omitted domain up to $\pi/y$ in absolute
  value, $\phi(ys)/y^2\ge\kappa s^2$ with
  $\kappa=2(1+a)/(3\pi^2(c+2|d|))$. Thus the omitted normalized
  integral is bounded by $e^{-64\kappa\pi^2}/(2\pi\,64\kappa\pi)$
  times a bound on $|g|$. Propagate this in the individual factors.
  Use 64 panels in $s$ and 24 in $y$ on the truncated domain.
  The exponent extends through $y=0$ by writing
  $(1-\cos(ys))/y^2=(s^2/2)\operatorname{sinc}^2(ys/2)$.
  Ten even Taylor terms for sinc have remainder at most
  $|z|^{20}e^{|z|}/21!$. The program covers the complex disks
  for $s$ of radius 0.45 with real $y$, and for $y$ of radius
  0.25 with real $s$, by interval boxes. It checks separation
  of the determinant from zero. For the latter bound average
  the bounds on the 16 equal real $s$ intervals. If $M_0,M_2$
  are the bounds on the normalized integrals with zero and two
  $h$ factors, Cauchy–Schwarz also bounds the product of two
  one-factor integrals by $M_0M_2$. Thus $128M_0^2M_2$ bounds
  the full integrand on the $y$ disks before multiplication by $b$.

## Removing visits to the taboo set

Index first arrivals by pairs $(z,l)$ with $z\in A$ and $z-l$
outside $A$. The column $F$ of first-arrival weights from the origin
with incoming $i=-x$ satisfies
$$
 (I+K)F=B,\qquad K_{(z,l),(z',l')}=Y(z-z')_{ll'},
 \qquad B_{(z,l)}=Y(z)_{li}.
$$
Indeed split every path arriving in the given state at its first
entrance to $A$. Its remainder is unrestricted and may be empty.
The weights wanted are therefore
$$
 w_e=X(0)_{ei}-\sum_{(z,l)}F_{(z,l)}X(-z)_{el}.
$$
The verifier solves these systems in batches and bounds the error
of the proposed solutions independently of the solver.

## Arithmetic and final comparison

Scalar quadrature data use 38-decimal mpmath interval arithmetic.
Enclose converted endpoints with the next binary64 numbers outward.
Use ordinary binary64, unit roundoff $u_*=2^{-53}$ and
$\gamma_n=nu_* /(1-nu_*)$. A matrix product of inner length $n$
on midpoint and radius data $(A,E),(B,F)$ has radius bounded by
$$
 \gamma_n |A||B|+|A|F+E|B|+EF
$$
about its computed midpoint. This is the standard dot product
rounding bound plus the data uncertainties, all products on
the right nonnegative. Apply the scalar version to individual
products and add input errors and one rounding error for sums.
The code increases the index in $\gamma_n$ by at least four,
enlarges dot-product error budgets by $1+8\gamma_{n+6}$
and uses $1+64u_*$ for short scalar expressions. These cover
rounding in the nonnegative bounds themselves, since a sum of
$n$ nonnegative products has relative error at most $\gamma_n$
and the short scalar chains have fewer than 32 operations.
Analytic bounds computed in binary64 have additional relative
padding of $10^{-12}$ or are absorbed in the $10^{-13}$ additive
padding of the final Green radii. All table radii are checked below
$10^{-8}$ before padding.

For $M=I+K$ let $C$ be the proposed inverse and $f$ the proposed
solution. Bound $\delta=\|I-CM\|_\infty$ using the maximum absolute
row sum and the same product estimates, including uncertainty
in $M$. The code checks $\delta<0.05$. Therefore $M$ is invertible
and
$$
 \|F-f\|_\infty\le
 \frac{\||C|\,|B-Mf|\|_\infty}{1-\delta}.
$$
Here absolute values for arrays are entrywise. The residual includes
input radii and product and subtraction errors. Multiply this error
bound by the absolute column sums of the return kernel, including
their radii, and add the data and arithmetic errors of the final
dot product. An additional $2\cdot10^{-12}$ is added to each
upper weight. This also covers absolute underflow errors on tiny
terms. Every weight used is checked positive.

The program multiplies explicitly to power 12 and increases the
result by a factor $1+64u_*$ for the eleven multiplication errors
and final scaling. Round upward at scale $10^{17}$ with one extra
unit. Incorporate the direction multiplicities in the integer
weights. A power iteration only proposes the vector. For each
nonempty row compute its integer weighted sum $s_j$ against the
positive integer vector $v$. At most six terms enter. The code
checks the bound of six times both operand maxima below $2^{62}$
and verifies
$$
 10s_j\le N v_j
$$
for every row, checking both sides below $2^{62}$. This gives
$L=N/10^{18}$. The last comparison $\ell^{11}N\le10^{18}$ is by
unbounded integer powers after clearing denominators. The claim
rounds the computed endpoint down.

Run `python3 -I run.py` with Python 3.12, NumPy 2.2.6 and mpmath 1.3.0.
Assertions must be enabled.
