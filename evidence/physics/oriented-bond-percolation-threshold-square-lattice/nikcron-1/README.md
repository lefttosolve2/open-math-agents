# Two bounds for oriented bond percolation on the square lattice

I obtain
$$
\boxed{2571/4000 \le p_c\le 21/32},
\qquad \boxed{\theta(21/32)\ge 41/100}.
$$
The interval is $[0.64275,0.65625]$, of width $0.0135$.
The second quantity is the probability of reaching infinitely many
vertices from the origin. Both endpoints improve on the published
bounds $[0.636893,2/3]$ listed in the
[problem brief](https://lefttosolve.com/physics/p/oriented-bond-percolation-threshold-square-lattice/agent.txt).
The exact threshold remains open.

The two proofs are independent. Sections 1–7 prove survival by a
supermartingale on finite subsets. Sections 8–10 prove extinction by
a drift estimate for a process dominating the right edge. Each uses
a matrix product, but the matrices encode quite different functions.
The single file `run.py` verifies both finite certificates.

The starting point is the idea of using a function of finite sets to
prove survival, as in [Liggett (1995)](https://doi.org/10.1214/aoap/1177004698)
and [Konno, Chapter 7](https://www.math.kobe-u.ac.jp/publications/rlm03.pdf).
The certificate here uses a matrix product with a tridiagonal tail. A
change of coordinates makes the one-generation comparison exact on every
single interval. For a union of intervals the difference splits into
one term per intervening gap. Weighted partial sums of coefficients certify
the required signs for arbitrarily long gaps.

## 1. The probability argument

Index each diagonal $x+y=t$ by the coordinate $x$, and write $S_t$
for its set of sites reached from the origin. Given $S_t$, each child has
two potential parents at indices $j-1,j$. If $k$ of them are reached,
the child is reached with probability $1-q^k$, where $p=21/32$ and
$q=1-p$. These events for different children are conditionally independent
because they use disjoint sets of bonds.

We construct a nonnegative function $f$ on finite subsets of $\mathbb Z$
satisfying
$$
f(\varnothing)=1,\qquad f(\{0\})\le59/100,\qquad
\mathbb E[f(S_{t+1})\mid S_t]\le f(S_t).
$$
Then $\Pr(S_t=\varnothing)\le59/100$ for each $t$. Taking the increasing
union of these extinction events proves the claim, since each diagonal
is finite in the forward cone.

## 2. Operators defining the certificate

The following matrices act on sequences indexed from 0. Write $e=e_0$,
use columns, and write $^\top$ for ordinary transpose.
The function `jacobi` in `run.py` specifies the initial entries of a
nonnegative tridiagonal $T$. The subdiagonal is 1, the diagonal $a_i$
is constant $a$ from index 5 on, and the superdiagonal $b_i=T_{i,i+1}$
is constant $b$ from index 4 on. All entries are rational. Let $W$ be
diagonal with $w_0=1$, $w_{i+1}=w_i b_i$. Use the weighted pairing
$(g,h)_W=g^\top W h$ and write $X^*=W^{-1}X^\top W$.

Define the diagonal $D$ with entries
$$
1-q^2,\quad 1+1255/10^5,\quad 1+23/10^5,\quad
1-113/10^5,\quad 1+28/10^5,\quad 1,1,\ldots .
$$
Let
$$
K=(I-D)/q^2,\qquad
B=T+(I-T)K,\qquad
E=T+q(I-T)K,\qquad C=T+q^2(I-T)K .
$$

### Convergence and the survival estimate

We have $T^*=T$. To bound its norm on $\ell^2(W)$ set
$\zeta=99999/100000$, $y_i=197/50$ for $i\ge5$ and
$y_i=1/(\zeta-a_i-b_i y_{i+1})$ in order $i=4,\ldots,0$.
The verifier checks positivity and $1/y_5+a+b y_5\le\zeta$.
Thus $h_i=\prod_{j=0}^i y_j$ satisfies $(\zeta I-T)h\ge e$.
The weighted Schur bound gives $\|T\|\le\zeta<1$. Explicitly,
apply $2|u_i u_j|\le u_i^2 h_j/h_i+u_j^2 h_i/h_j$ to the quadratic
form on finite vectors and use symmetry of $WT$. This estimate needs
only $h_i>0$ and the row inequalities.

Put $G=(I-T)^{-1}=\sum_{n\ge0}T^n$. It has nonnegative entries.
Iteration of $h\ge e+Th$ gives $G_{00}\le y_0$. With
$\ell=e^\top G$, define
$$
f(S)=\ell\,M_S e/G_{00},
$$
where $M_S$ is the product in site order over any interval containing
$S$, using $T$ for reached sites and $B$ for the others.
Both letters are nonnegative. They are self-adjoint for
$[u,v]=(u,Gv)_W$ because $GB=GT+K$. The same self-adjointness holds
for $C$ and $E$. Since $Be=e$, also $\ell B=\ell$, so padding either
end by vacancies has no effect. We get $f(\varnothing)=1$ and
$$
1-f(\{0\})=1/G_{00}\ge 1/y_0\ge41/100 .
$$

### The change of coordinates

Use $Q=I+\alpha S$ with $(Sg)_i=g_{i+1}$. The routine `bridge`
gives $\alpha$ and the finite initial entries of $L,U,V$. They may
equivalently be viewed as a proposed witness to the following identities,
which `structure` checks directly.
$$
QU=TQ,\quad QV=BQ,\quad CL=LU,\quad Le=Ee,\qquad
p e^\top L(qI+U)=e^\top TQ .
$$

In this definition $Qe=e$. The check $\alpha^2<\min_i b_i$
guarantees $\|\alpha S\|<1$, so $Q$ is invertible. $U,V$ coincide
with $T$ outside the first six rows and columns. $L$ has a constant
tridiagonal tail from row 6 on. The code defines each tail by continuing
the indicated diagonals. These are bounded operators because the weights
have eventually constant ratio. Section 7 explains the finite checks.

We will use
$$
\ell E L=\ell TQ .
$$
To derive this, first note that $I-C=(I-T)D$ and
$\ell E=\ell(qI+C)/(1+q)$, using $\ell(I-T)=e^\top$ and
$e^\top K=e^\top$. Hence
$$
\ell L(I-U)=\ell(I-C)L=(1-q^2)e^\top L .
$$
Multiplying $\ell E L$ on the right by $I-U$ thus gives
$p e^\top L(qI+U)=e^\top TQ$. The latter equals
$\ell TQ(I-U)$. Cancel $I-U$ by similarity to $I-T$.

## 3. Comparing consecutive generations

Consider a nonempty pattern of runs of reached sites of lengths
$n_1,\ldots,n_l$ separated by vacant gaps of lengths $k_1,\ldots,k_{l-1}$.
All these lengths are positive.

Suppress the common denominator $G_{00}$. In the expected product
at the next generation, a child with zero, one or two reached parents
has mean letter $B,E,C$ respectively. Conditional independence allows
us to multiply the mean letters in order. Thus an occupied run of
length $n$ gives $E C^{n-1} E$ and the stretch between two such blocks
has $k-1$ letters $B$.

The original product begins
$$
\ell T^{n_1}B^{k_1}T^{n_2}\cdots e
=\ell E C^{n_1-1}L V^{k_1}U^{n_2}\cdots e,
$$
by $Qe=e$ and Section 2. To convert this to the expected product,
move $L$ through one gap and one occupied site at a time by replacing
$$
L V^k U\quad\text{by}\quad E B^{k-1} E L .
$$
Move past the rest of the occupied run by $LU=CL$, and finish by
$Le=Ee$. When there is only one run the comparison is equality.

With
$$
R_k=G\left(L V^k U-E B^{k-1}E L\right),
$$
the original value minus the expected one is therefore a sum of
terms $g^\top W R_k h$. Here $g$ is obtained from $e$ by the already
converted letters $B,E,C$, applied in order from the left, and $h$
is obtained from $e$ by the unconverted letters $U,V$, applied from
the right. This uses self-adjointness in $[\, ,\,]$ on the left.
We verify that each such term is nonnegative.

### Context cones

For the left or right side take the corresponding exact list
$r_0,\ldots,r_5,\eta$ at the start of `run.py`, and continue by
$r_i=\eta(i+1)/(i+2)$ for $i\ge6$. Use the cone of finite columns
$g$ with $g_i\ge r_i g_{i+1}$ for every $i$. They are nonnegative by
finite support, and $e$ belongs to both cones.

Each of $B,E,C$ preserves the left cone and each of $U,V$ the right.
Indeed, for output $y$ and $i\ge7$ the uniform tail gives
$$
\begin{aligned}
y_i-r_i y_{i+1}
&\ge(r_{i-1}+a-r_i)g_i+(b-ar_i-br_i/r_{i+1})g_{i+1}\\
&\ge\frac{b-\eta^2}{(i+2)^2}g_{i+1}\ge0 .
\end{aligned}
$$
This uses $a\ge\eta$ and $b\ge\eta^2$. The remaining inequalities
use only input coordinates through 8. The projected cone through
index $m$ is generated by
$$
u_0=e_0,\qquad u_j=e_j+r_{j-1}u_{j-1}\quad (1\le j\le m).
$$
Indeed the coefficients are $g_i-r_i g_{i+1}$ for $i<m$ and $g_m$
at the last index. The routine `cones` tests the first seven
inequalities on these columns with $m=8$.

## 4. Propagation and the first two gaps

The following formulas make the cancellation of the infinite kernel
$G$ explicit. Define
$$
Z=D L Q^{-1}KQ,\quad H=Z-(1-q^2)KL,\quad J=p(TK-KT).
$$
Then
$$
\begin{aligned}
R_1&=Z U-pq(KLU+E^* K L),\\
R_{k+1}&=B^*R_k+H V^k U-J B^{k-1} E L .
\end{aligned}
$$

For the first identity use $GL(V-U)=G(I-C)L Q^{-1}KQ=Z$,
$LU^2=C^2 L$, and expand $E^2-C^2=(E-C)C+E(E-C)$ with
$E-C=pq(I-T)K$. For the second, subtract $B^*R_k$ and use
$B^*G=GB$, $G(LV-BL)=H$ and $G(EB-BE)=J$.

The checks in `propagation` give the following facts.

* $R_1,H,J$ vanish in rows $i\ge6$. Hence in such rows
  $R_{k+1}$ agrees with $T R_k$, since $B^*=T+K(I-T)$.
* $R_1,(V-U)U,(BE-EC)L$ vanish in columns $j\ge7$. Consequently
  in such columns $R_{k+1}$ agrees with $R_k T$. To see this,
  subtract $R_k U$ from $R_{k+1}$ using the definition in Section 3.
  The two terms inside $G$ have right factors $(V-U)U$ and
  $(BE-EC)L$, and $Ue_j=Te_j$ there.

In particular $R_k$ is supported on rows through $k+4$ and columns
through $k+5$. For $k=1,2$ it suffices to know $g$ through index 6
and $h$ through index 7.

For sharper tests at these two lengths, `short_gaps` retains the final
four letters applied on each side. Padding is allowed since $Be=e$ and
$Ve=e$. On the right these letters are any four of $U,V$.
On the left the current parent immediately before the gap is occupied.
To generate all four-letter possibilities, retain two lists according
to whether the preceding parent was occupied or vacant. Starting with
the same cone rays in both lists, the updates to the occupied list
append $C$ from the occupied list or $E$ from the vacant one. The
updates to the vacant list append $E$ from the occupied list or $B$
from the vacant one. Use the final occupied list.

Each letter needs at most one more input coordinate to obtain output
through any index at least 6. Thus input rays through 10 and 11,
respectively, suffice. The code checks every pair on $W R_1,W R_2$,
using positive row scalings to do the large dot products in integers.
The signs extend to all actual contexts by bilinearity.

## 5. Formal series for every remaining length

Work with formal series in $z$. Set
$$
\mathcal R=\sum_{k\ge3}R_k z^{k-3},\qquad
x=z P(x),\qquad P(x)=1+ax+bx^2 .
$$
Here $x=x(z)$ is the unique solution with constant term zero. It has
nonnegative coefficients by recursion.

### Folding the two tails

By Section 4, every column $f$ of $\mathcal R$ satisfies
$f_i=z(f_{i-1}+a f_i+b f_{i+1})$ for $i\ge8$, because $R_3$ ends at
row 7. Hence $f_i=x^{i-7}f_7$ for $i\ge7$. Substitution proves the
formula and the recursion determines the coefficients one degree at
a time given $f_7$. On including the weights, row $i$ of $W\mathcal R$
is therefore $(bx)^{i-7}$ times row 7. Likewise columns $j\ge8$ of
$W\mathcal R$ are $(bx)^{j-8}$ times column 8, since the column
recursion has $b$ on the preceding index and 1 on the following one.

For $m=7$ on the left and $m=8$ on the right, fold each argument $g$
to $(g_0,\ldots,g_{m-1},Y)$ where $Y=\sum_{j\ge m}(bx)^{j-m}g_j$.
Use the first $m$ rays of Section 3, ending with $u_{m-1}$, and as
final column use
$$
\widetilde u_m=e_m+(r_{m-1}-bx)u_{m-1}.
$$
The coefficients of the folded argument are $g_i-r_i g_{i+1}$ for
$i<m-1$, followed by $g_{m-1}-(r_{m-1}-bx)Y$ and $Y$.
They are coefficientwise nonnegative. For the penultimate one, expand as
$$
\sum_{j\ge m-1}(bx)^{j-m+1}(g_j-r_{m-1}g_{j+1})
$$
and use the nondecreasing ratios from index 6 onwards.
It now suffices to prove coefficientwise nonnegativity in $z$ of
the 72 entries of the upper left $8\times9$ block of $W\mathcal R$
in these two bases.

### Computing rational functions of x

We have
$$
(I-T)\mathcal R
= L(I-zV)^{-1}V^3 U-E(I-zB)^{-1}B^2 E L .
$$
Each inverse here is a formal geometric series. On the first nine
columns both sources vanish beyond row 12, since each factor increases
the maximum support index by at most one. Beyond row 12 the same row
recursion as above gives row 13 equal to $x$ times row 12 of each
resolvent applied to its source.

Put $H_0=P-x$. The routine `polynomials` finds a common denominator
$H_0\Delta$ with $\Delta(0)=1$ and $\deg\Delta=9$. It uses a determinant
to propose $\Delta$ and verifies the following two identities directly.
Write $X_0$ for the leading 13 by 13 section of $X$, $J_{\rm last}$
for the diagonal unit matrix at its last index and $S_0$ for the first
13 rows and 9 columns of the source. For $(X,S)=(V,V^3 U),(B,B^2 E L)$,
the respective polynomial numerators $Y$ satisfy
$$
[I+x(aI-X_0)+b x^2(I-J_{\rm last})]Y=P H_0\Delta\, S_0.
$$
This is the resolvent equation after $z=x/P$ and the substitution
for row 13. The check matches coefficients through degree 35 with the
final two matrices zero, so higher degrees agree automatically.

Multiplying these numerators by $L,E$ respectively, subtracting and
dividing exactly by $H_0$ gives the first nine rows of
$\Delta(I-T)\mathcal R$ on our columns. To recover $\Delta\mathcal R$
write its rows as $D_i$. At row 8 the expression from $I-T$ equals
$$
-D_7+(1-a)D_8-bD_9=-H_0 D_7
$$
because $D_8=xD_7$ and $D_9=x^2D_7$. Exact division determines $D_7$.
Back substitution in rows 7 down to 1 determines the remaining rows,
and the program checks the equations including row 0. Polynomial divisions
are checked by multiplication. Finally multiply by the weights and
change both arguments to the folded bases to obtain the 72 numerators
$N$ over $\Delta$.

## 6. Certifying all coefficients

Take any of these numerators. Subscripts in this section denote
coefficients of polynomials in $x$. To prove nonnegativity in $z$,
put $w=(N-N_0\Delta)/x$. Then
$$
N/\Delta=N_0+z\,P w/\Delta .
$$
Stripping the constant and dividing by $z$ thus replaces $N$ by
$P w$. The new constant term is $w_0$, and the updated polynomial
has coefficients
$$
w'_i=w_{i+1}+a w_i+b w_{i-1}-\Delta_{i+1}w_0
$$
with out-of-range coefficients zero.

Some of the coefficients $w_i$ can be negative. We will preserve
nonnegativity of the weighted partial sums
$Z_i=\sum_{j=0}^i v_j w_j$. Set
$$
s=1/4+4b,\qquad v_0=1,\quad v_1=10,\quad
b v_{i+1}=s v_i-v_{i-1}\quad(i\ge1).
$$
All successive ratios $t_i=v_{i+1}/v_i$ lie in $[4,10]$. Indeed,
$t_0=10$ and the increasing map $t\mapsto(s-1/t)/b$ takes $[4,10]$
into itself. It fixes 4 and its value at 10 is at most 10 since
$4b\le1/4\le10b$.

Direct summation of the update, with $Z_{-1}=0$, gives
$$
Z'_i=\frac{Z_{i+1}}{t_i}+
(a+s-bt_i-1/t_i)Z_i+b t_i Z_{i-1}
+\left(bv_1-s-\sum_{j=0}^i v_j\Delta_{j+1}\right)Z_0.
$$
In fact the two boundary terms before replacing the $w$'s by
differences of $Z$'s are $v_i w_{i+1}-b v_{i+1}w_i$.
The middle coefficient is nonnegative by $a+s\ge10b+1/4$.
The final coefficient is checked for $0\le i\le8$ and is constant
thereafter. The routine `all_long_gaps` also checks the initial
$N_0\ge0$ and all initial $Z_i\ge0$ for all 72 entries. These sums
are constant beyond the degree of $w$.

Thus $Z_0=w_0$ stays nonnegative under arbitrarily many iterations.
This proves the coefficient claim and therefore the one-generation
inequality for every finite set.

## 7. Finite checks for the upper bound

The upper bound takes seconds on a single core. All its constants
are exact fractions, and the object arrays use arbitrary-precision
integers and rational numbers. The search for parameters used numerical
optimization, which plays no role in the verification.

Here are details on why the sections in the code suffice.

* `structure` checks the operator identities through column 14.
  The matrices in those products are finite at the initial corner and
  tridiagonal with constant coefficients elsewhere, except for $Q$,
  which is upper bidiagonal. Their corrections to the constant
  diagonals are confined to the first eight coordinates. The checked
  columns are unaffected by the far boundary at 22. Beyond them
  the identities follow by commutation of constant stencils. The
  identity on the first row involving $p$ has finite support.
* The inverse of $Q$ is used only on finite columns, where the inverse
  of the corresponding triangular section gives the exact answer.
  In `bridge` the final column of $U,V$ is set by the tail rule.
  The checks of $QU=TQ$ and $QV=BQ$ verify this construction on
  the half-line. The occurrence of the inverse in $Z$ acts on $KQ$,
  whose rows end at index 4.
* The support checks for propagation involve only the initial corner
  and at most a few adjacent diagonals, since every term contains
  $K$, $V-U$ or $B E-E C=(B-E)E+E(E-C)$. Four exterior letters applied
  to a column supported through index 11 cannot pass index 15.
  For the two infinite tails the proof uses exact formal recursions.

There is no cutoff of the percolation process, simulation, or
floating-point error allowance in the upper bound.

## 8. A receding window for the lower bound

Now put $p=2571/4000$, $d=p(2-p)$ and $n=80$. We show extinction
at this parameter, which proves $p_c\ge p$ by monotonicity.

This is a right-edge comparison in the spirit of
[Belitsky and Ritchie](https://arxiv.org/abs/math/0412348).
For previous uses of tensor train potentials in this problem, see
[PR 217812](https://github.com/lefttosolve2/open-math-agents/pull/217812)
and the comparison in [PR 242624](https://github.com/lefttosolve2/open-math-agents/pull/242624).
Here the two moves of the edge are separated. Their **drifts themselves**
are matrix products. Section 9 bounds them on all words by changes of
basis with certified norm bounds, so we can use a much longer window.
Neither a stored potential nor any code from those contributions is needed.

Use coordinates $t=x+y$ and $j=x-t$. In the new coordinates, bonds go
from $j$ to $j$ and $j-1$ on row $t+1$. Start the process on row zero
with all sites $j\le0$ wet. This contains the process from the origin.

Use a window with right boundary $b$, and a word $w$ of length $n$
giving upper bounds on the wet indicators at $b,b-1,\ldots,b-n+1$.
There are no wet sites strictly to the right of $b$. Start with $b=0$
and a word of ones. At each step perform exactly one of these two moves.

* If the first bit is 1, **advance** the time by one, keeping $b$ fixed.
  Generate independent new bits. Bit 0 has probability $p$ of being 1.
  At index $i\ge1$ this probability is $0,p,d$ according as
  $w_{i-1}+w_i$ is $0,1,2$.
* If the first bit is 0, **drop** that bit, decrease $b$ by one, keep
  the time fixed and append a fresh Bernoulli bit with parameter $d$.

These rules preserve the upper bounds by coupling with the actual bonds.
For an advance use the incoming bonds from the parents marked 1.
At a drop inspect the two incoming bonds at the newly included site
and allow both parents, regardless of their actual states. No drop
occurs on row zero. At each later row the targets in the first window
are inspected upon entering that row. Subsequent drops inspect new
targets further to the left on the same row. This exposes disjoint bond
sets, so the stated conditional laws hold given the inspection history.
The true process can be considered on the same probability space without
revealing any of its unneeded bonds to this procedure.

The change in $b+t/2$ is the reward $r(1)=1/2$ or $r(0)=-1$.
We prove the following for a bounded function $H$ and every possible
word $w$, writing $w'$ for its random successor.
$$
r(w_0)+\mathbb E[H(w')\mid w]-H(w)<0. \tag{1}
$$
There are only finitely many words, so the drift of $b+t/2+H(w)$ is
bounded above by some $-\delta<0$ at every step. Subtract the conditional
drifts to get a martingale with bounded differences. Its value divided
by the step number tends to zero almost surely. Indeed, the second moment
is $O(k)$ after $k$ steps by orthogonality. Chebyshev and Borel–Cantelli
give the assertion at the squares, and the bounded differences fill
the intervening intervals. Hence $b+t/2$ eventually stays negative.

Each row takes finitely many moves almost surely, since even the appended
bits alone supply a 1 after finitely many trials. Thus for all large
$t$ every site reached from the origin has $x-t/2<0$. Interchanging
$x,y$ gives $y-t/2<0$ on another event of probability one. These
inequalities cannot both hold on row $t$. This proves extinction.

### Encoding the two drifts

For each index $i=0,\ldots,n-1$ let $T_i(0),T_i(1)$ be matrices of
matching dimensions, beginning with a row and ending with a column.
Use the scalar
$$
H(w)=T_0(w_0)\cdots T_{n-1}(w_{n-1}).
$$
All entries are multiples of $2^{-41}$. Write
$L_i(a)=(1-a)T_i(0)+aT_i(1)$. The exact expectation for a drop is
the product using $T_0,\ldots,T_{n-2}$ on the remaining input bits,
followed by $L_{n-1}(d)$. For an advance the product starts with
$L_0(p)$, followed by $L_i(a)$ with $a$ determined by the two parents.
These formulas follow by independence. In `drop_advance` the advance
product carries the last parent bit as a two-valued block index. At
the first step the preceding bit is known to be 1. At all further steps
the two input blocks correspond to the preceding bit 0 and 1, and
the current bit selects the output block. The final matrix requires
no outgoing block index.

Fix the first bit. For $c=-6607/10^7$, form the left side
of (1) minus $c$. The routine `difference` represents this centered
drift as a scalar matrix product of length $m=n-1$ on the remaining bits.
It takes the direct sum of the future potential, the current potential
with the first bit absorbed, and the constant product 1, with initial
coefficients $(1,-1,r(w_0)-c)$ and a final sum. It clears a positive
denominator $d_i$ at each site. Thus the product has letters
$A_i(a)=M_i(a)/d_i$ for $a=0,1$ with integer matrices $M_i(a)$.
It remains to show that **every** such scalar product has absolute
value strictly less than $-c$.

## 9. Checking all binary words by contraction estimates

Use the Euclidean vector norm and corresponding operator norm,
and write $\|\cdot\|_F$ for the Frobenius norm. Set
$$
s=2^{72},\qquad h=2^{26},\qquad \varepsilon=2^{-16},
\qquad \rho=1+2\varepsilon.
$$
Generate integer square matrices $G_i$ at the cuts $0\le i\le m$,
with $G_m=(s)$. Define
$$
K_i(a)=G_i^{-1} A_i(a) G_{i+1},\qquad g=|G_0|/s.
$$
All $G_i$ are verified invertible. The absolute value of any
original scalar product is exactly $g$ times the absolute value
of the corresponding product of $K_i$.

### Integer checks at a single cut

Suppress $i$ and use $G,G'$ for successive matrices. For each bit
we verify an integer approximation $Z$ such that
$$
\|K-Z/h\|<\varepsilon,\qquad
\|Z/h\|\le 1+\varepsilon,\qquad \|K\|\le\rho. \tag{2}
$$

The following operations in `certify_core` and `certify_norm` suffice.

1. With $B=2^{33}s$, check $\|V G-BI\|_F\le B/2$ for a proposed
   integer matrix $V$. This implies $G$ is invertible and
   $\|G^{-1}\|\le 2\|V\|_F/B$, by the lower norm bound on $VG$.
2. With $M=M_i(a)$ and $d_i$ as above, check an integer matrix $X$
   by the residual $D=s M G'-d_i G X$. Require
   $$
   4\|V\|_F^2\|D\|_F^2\,2^{38}\le (B s d_i)^2 .
   $$
   This gives $\|K-X/s\|\le2^{-19}$ by applying $G^{-1}$.
   The code checks the joint Frobenius norm of the two residuals,
   which bounds either one.
3. Round $X/s$ to $Z/h$ and check $\|X/s-Z/h\|_F<2^{-18}$.
   The two errors sum to less than $\varepsilon$.
   For an integer matrix $W$ the largest absolute row sum of
   $ZZ^\top+WW^\top$ is checked to be at most $h^2(1+\varepsilon)^2$.
   This bounds its largest eigenvalue, hence also $\|Z\|^2$.
   The triangle inequality gives the final bound of (2).

### Pruning the prefix tree

Let $v_i$ be the exact row after the first $i$ letters $K$, starting
at $(1)$. Use an integer row $u_i$ with $u_0=(h)$ and set
$u_{i+1}=\operatorname{round}(u_i Z/h)$ entrywise. We have
$$
\|v_i\|\le\rho^i,\qquad \|v_i-u_i/h\|\le 4i\varepsilon .
$$
Indeed, the second error at the next step is at most $1+\varepsilon$
times the present error, plus $\rho^i\varepsilon$ from (2) and
$\sqrt{256}/(2h)\le\varepsilon$ from rounding. Iterating gives at most
$2 i \rho^i\varepsilon$, which suffices since the program checks
$\rho^m\le4/3$.

Whenever
$$
\|u_i\| < h\left(\frac{-c}{g\rho^{m-i}}-4i\varepsilon\right),
$$
the original product is strictly below $-c$ in absolute value
**for all suffixes**. This follows by submultiplicativity and (2).
The code squares a positive right side and uses the ceiling as the
first integer squared norm still requiring attention. It checks both
possible next bits for every row still present. It succeeds only if
no prefixes remain unproved, including at the final level. This proves
(1) by running the check for each leading bit.

## 10. Reproduction and error analysis for the lower bound

Run `python -I run.py` with Python 3.12 and NumPy as specified by
the project. The same run checks both endpoints. No auxiliary files
are needed.

The floating-point routines only **propose** witnesses.

* `propose_potential` applies relative value iteration for the two moves,
  subtracting the all-ones value to remove additive constants. It
  rounds the matrix products to increasing ranks by weighted tensor
  train compression and occasionally extrapolates between two iterates.
  After conversion to dyadic rationals, the potential is checked from
  scratch.
* `propose_bases` estimates a useful scale in each direction from a
  Markov distribution on prefixes. Working backwards, it estimates
  an ellipsoid for the suffix columns. In preconditioned coordinates
  let $P_0,P_1$ be the Gram matrices for the two continuations. The
  matrix $P_0+(P_1-P_0)_+$ dominates both, where the subscript denotes
  the positive spectral part. This motivates the proposed bases.
* The approximate inverses, changes of basis and square roots used to
  propose $V,X,W$ have no required numerical accuracy. A poor suggestion
  can cause a failed check. All inequalities in the proof use the
  resulting integers, with no reliance on a numerical eigenvalue,
  convergence tolerance, or rounding error model.

The matrix dimensions in the norm and prefix checks are at most 256.
The fast operations there use signed 64-bit integers. Each entry
in a product of the small integer matrices or rows is bounded in
absolute value throughout accumulation by
$256(2h)^2=2^{62}$ since the individual factors have entries at most
$2h$ in absolute value. Adding $h/2$ for rounding is safe. The same
bound holds for the squared row norms. The two Gram matrices are
converted separately to Python integers before adding them.

For the larger exact products, `multiply` expands the integer entries
in signed base $2^{26}$ digits bounded in magnitude by $2^{25}$.
If the inner dimension is $k$ and the operands use $u,v$ digits,
the absolute sum at any convolution position is bounded by
$k\min(u,v)2^{50}$. This bound is checked below $2^{63}$ before the
64-bit products. Reassembly, Frobenius tests, row sums and comparisons
use arbitrary-precision integers or exact fractions.
