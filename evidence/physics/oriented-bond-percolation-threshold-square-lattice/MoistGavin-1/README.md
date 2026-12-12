# Extinction at 0.64290 for oriented bond percolation

For the directed square lattice with independent bond parameter $p$,
the certified interval is
$$
  6429/10000 \le p_c \le 1.
$$
The upper endpoint follows the brief's convention for a one-sided
claim. The result improves the lower endpoint 0.64275 proposed in
[nikcron's PR 260597](https://github.com/lefttosolve2/open-math-agents/pull/260597).
It leaves the exact value open.

The comparison below uses the two moves introduced there. It replaces
the two-wet-parent bound at the unseen edge by a stationary one-column
process. It also changes the window from 80 to 92 bits, uses a new
tensor search schedule and tests the sign of the remaining leaves.
For background on finite-width comparisons see
[Belitsky and Ritchie](https://arxiv.org/abs/math/0412348).
The proof here needs no numerical bound from those sources.

## A stationary column at the edge

Fix $p=6429/10000$, $q=1-p$, $a=p/(1-pq)$ and $n=92$.
Use coordinates $t=x+y$, $j=x-t$. Each site has children at
$j,j-1$ on the next row. Call a site wet if reached from the origin.
We maintain an upper boundary $b$ and a binary word $w$ of length
$n$. All wet sites have $j\le b$ and bit $w_i$ dominates the wet
indicator at $b-i$, $0\le i<n$. Begin with $b=t=0$ and all bits
one. The following transitions preserve this domination.

* If $w_0=1$, increase $t$ by one, retaining $b$. Use the independent
  bonds into the new window from parents marked one. Conditional on the
  exposed information this gives independent bits, with probability $p$
  at position zero and probability $1-q^{w_{i-1}+w_i}$ at $i>0$.
* If $w_0=0$, decrease $b$ by one, remove the initial zero and append
  an independent Bernoulli bit of mean $a$. Time does not change.

To justify the second rule, the entering position $j=b-n$ (old $b$)
is strictly negative and to the left of every window so far. Group all
bonds by the column of their **target**. Neither a previous advance
nor a previous drop has read a bond of this column. In particular the
choice of time and of the next column is measurable from information
outside it. More formally, at a given entering position all events
selecting it and the current time use only columns strictly to its right.

Start a binary chain in this column at time 0 with an independent
Bernoulli($a$) bit. At each row apply the actual incoming bonds, using
the preceding chain value for the same-column parent and allowing the
parent at $j+1$ to be wet unconditionally. This dominates true wetness
pathwise since the column is initially dry. The marginal update is
$z\mapsto p+qpz$. It fixes $a$, so at the chosen time we can use the
chain value as the fresh bit in the drop rule. Only bonds through this
time are needed, leaving all subsequent advances fresh. The domination
does not condition on the true cluster. It is a coupling using the
observations of the comparison process alone.

## Why a drift check gives extinction

The change of $b+t/2$ per move is $r(0)=-1$ or $r(1)=1/2$ according
to the leading bit. The verifier constructs a real function $H$ on
words and checks, for every word, that
$$
D(w)=r(w_0)+\mathbb E[H(w')\mid w]-H(w)<0.
$$
There are finitely many words, so $H$ is bounded and the drift is
bounded above by a strictly negative constant. Subtract the conditional
drifts from $b+t/2+H(w)$ to get a martingale with bounded increments.
Its value divided by the move count tends to zero almost surely:
orthogonality gives a second moment growing at most linearly, Chebyshev
and Borel–Cantelli give convergence on square indices, and bounded
increments fill the gaps. Thus $b+t/2$ eventually remains negative.
Each row ends after finitely many moves almost surely since repeated
drops append independent bits with positive chance of one.

It follows that on every sufficiently late row any wet site has
$x-t/2<0$. Reflection gives $y-t/2<0$ eventually with probability one
as well. Since $x+y=t$, those rows are dry. This proves extinction,
and monotonicity in the bond probability proves the claimed lower bound.

## Forming the two products

Write $H(w)=T_0(w_0)\cdots T_{n-1}(w_{n-1})$, with a row first
and column last, and $L_i(z)=(1-z)T_i(0)+zT_i(1)$.
For a drop the future product shifts the remaining bits to positions
0 through $n-2$ and ends with $L_{n-1}(a)$. For an advance the
expectation is $L_0(p)$ times the $L_i(1-q^{w_{i-1}+w_i})$ in order
by conditional independence. The program carries the preceding bit
as a two-valued block index, starting at one for the advance. The new
input bit selects the outgoing block and the final factor eliminates
the block index. The present product absorbs the leading bit into the
first factor on the remaining word. The routine below tests the two
resulting drifts with center $c=-97/100000$.

## How the finite inequalities are certified

Here are details of the numerical certificate. The integer change of basis
and ellipsoid method follow nikcron's [oriented bond
certificate](https://github.com/lefttosolve2/open-math-agents/pull/260597).
We use a signed comparison at the leaves so a large *negative* residual
cannot spoil a valid drift test.

For each leading bit, the remaining $m=n-1$ bits select one of two
rectangular matrices $A_i(0), A_i(1)$ at step $i$ for $0\le i<m$.
The product is a scalar $D-c$, where $D$ is the drift to be tested
and $c<0$ is the chosen center. The goal is to show $D-c<-c$.
The function `difference` takes block direct sums with the constant
product 1, puts the signed coefficients into the first row, and adds the
last columns. Each cut has a common positive integer denominator
$d_i$ for the two letters, so $A_i=M_i/d_i$ with integer $M_i$.

All choices of the potential and coordinate systems are proposals.
The potential actually used has entries rounded to multiples of $2^{-41}$.
The verifier forms the letters afresh from these rationals. The cut
matrices $G_i$ are integers, with $G_m=[s]$, $s=2^{72}$ and
$g=G_0[0,0]/s>0$. Set
$$K_i=G_i^{-1}A_iG_{i+1}.$$
Thus $D-c=g\prod K_i$. The floating point proposal first estimates
typical prefix directions, then encloses suffixes by a sequence of
ellipsoids. No property of this fit, eigensolver or value iteration is
needed for the following checks.

### Certifying each pair of letters

Write $G=G_i$, $G'=G_{i+1}$, $d=d_i$, $h=2^{26}$, $B=2^{33}s$,
$\epsilon=2^{-16}$. Norms are Euclidean operator norms unless marked
F for Frobenius.

1. A proposed integer $V$ satisfies $\|VG-BI\|_F\le B/2$. Applying this
   inequality to vectors shows $G$ is invertible and
   $\|G^{-1}\|\le2\|V\|_F/B$.
2. For an integer $X$ approximating $sK_i$, form
   $R=sM_iG'-dGX$. Check
   $4\|V\|_F^2\|R\|_F^2\,2^{38}\le(Bsd)^2$.
   It follows that $\|K_i-X/s\|\le2^{-19}$. The joint check
   concatenates the two letters, so each one obeys this bound.
3. For each letter check the integer rounding $Z$ satisfies
   $\|Z/h-X/s\|_F<2^{-18}$. With a proposed integer slack factor $W$,
   each absolute row sum of $ZZ^\top+WW^\top$ is checked to be at
   most $h^2(1+\epsilon)^2$. The symmetric matrix has operator norm
   bounded by this row sum, and $WW^\top$ is positive semidefinite.
   Hence $\|Z/h\|\le1+\epsilon$. Combining errors gives
   $\|K_i-Z/h\|<\epsilon$ and $\|K_i\|\le\rho=1+2\epsilon$.

### A finite check covering every suffix

Let $v_i$ be the prefix row after $i$ exact $K$ factors. Start with
$u_0=[h]$ and round $u_iZ/h$ to integers to obtain $u_{i+1}$.
Then $\|v_i\|\le\rho^i$ and $\|u_i/h-v_i\|\le4i\epsilon$.
Indeed a previous error is amplified by at most $1+\epsilon$,
the letter contributes at most $\rho^i\epsilon$, and rounding
contributes at most $\sqrt{256}/(2h)<\epsilon$.
Iterating gives at most $2i\rho^i\epsilon$ and the program checks
$\rho^m\le4/3$.

Drop a prefix only when
$$
\|u_i\| < h\left(\frac{-c}{g\rho^{m-i}}-4i\epsilon\right).
$$
Even after the worst suffix this makes the absolute centered drift
strictly smaller than $-c$. For the integer squared norm we retain
values at least the ceiling of the positive squared cutoff. Every
retained prefix is expanded both ways. At $i=m$ the row is a scalar
and the same strict inequality on $u_m$ itself suffices, since only
an upper bound is required. Any failure aborts the computation.

### Arithmetic safety and reproduction

All final inequalities use integers or fractions. For the prefix products
and the Gram matrices the signed 64-bit operands have magnitude at most
twice the grid size. With at most 256 terms the sum of absolute products
is at most $2^{62}$, including for squared row norms. The rounding offset
also fits. Gram matrices are converted to unbounded integers before addition.

For larger integer products the code uses signed digits of magnitude
at most $2^{25}$ in base $2^{26}$. For a dot product of length $k$
and operand lengths $u,v$ in digits, the absolute contributions to any
one convolution diagonal sum to at most $k\min(u,v)2^{50}$. The program
checks this is below $2^{63}$. Carries and reconstruction use Python integers.

Run with Python 3.12 and NumPy 2.2.6. The proposal performs relative
value iteration with weighted tensor rounding, extrapolation, and a
last stage alternating full compression with projected updates. The
projected sweep is adapted from [nikcron's contact process
code](https://github.com/lefttosolve2/open-math-agents/pull/260497)
at f1bd6eb14c90db3706c4f2c1385185a4384e56cd. The extinction verifier
and remaining search routines are adapted from PR 260597, commit
5c0d806638b7a39bdbf6289d91665bcb9daa4d33, under Apache 2.0.
The numerical search supplies candidates only. An inaccurate proposal
can cause failure, never acceptance of an unchecked inequality.
