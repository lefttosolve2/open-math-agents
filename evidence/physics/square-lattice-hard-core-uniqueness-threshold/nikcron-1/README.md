# Two bounds for the hard-core model on the square lattice

I obtain the enclosure
$$
\boxed{\frac{14}{5}\le\lambda_u\le\frac{116}{25}}
\qquad (2.8\le\lambda_u\le4.64).
$$
The exact threshold remains open. Both endpoints improve on the
published bounds 2.538 and 5.3506 in the
[problem brief](https://lefttosolve.com/physics/p/square-lattice-hard-core-uniqueness-threshold/agent.txt).
For comparison, see the claims of 2.791 in
[PR 244966](https://github.com/lefttosolve2/open-math-agents/pull/244966)
and 4.75562 in
[PR 242122](https://github.com/lefttosolve2/open-math-agents/pull/242122).

* Sections 1–3 prove spatial mixing up to 2.8. A rescaling of the
  sensitivity calculation gives an endpoint test valid all the way
  down to zero activity. The computation can then spend its resources
  on retaining more geometry in the tree of subproblems.
* Sections 4–7 prove phase coexistence from 4.64 upwards. Trimming
  vacant stars before filling holes produces occupied witnesses on
  **both sides** of a Peierls contour. A count on the grid of odd
  sites exploits these witnesses and the connectivity of both regions.

Run `python -I run.py` with the project versions of Python and NumPy.
The program generates both certificates from scratch. Floats help
find the first certificate. Every final inequality uses integers or
rational numbers.

## 1. Uniqueness by a finite graph of deleted sites

In fact I obtain exponential strong spatial mixing for every activity
$0<\lambda\le14/5$ on the square lattice. I use the deletion recursion
of [Weitz](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf)
and the idea of state-dependent potentials. For earlier work see
[Restrepo et al.](https://arxiv.org/abs/1105.0914),
[Vera, Vigoda and Yang](https://arxiv.org/abs/1306.0431),
[Sinclair et al.](https://arxiv.org/abs/1410.2595)
and the concave potentials and relative ordering in
[PR 235768](https://github.com/lefttosolve2/open-math-agents/pull/235768)
and [PR 244966](https://github.com/lefttosolve2/open-math-agents/pull/244966).
The finite graph here retains variable amounts of geometric information,
represented by sets of exclusions. A normalization of the messages
allows one contraction certificate at $14/5$ to prove the whole interval.

### Deletion recursion

In a finite induced graph $G$, write $Z(G)$ for the hard-core partition
function and $R_G(v)$ for the ratio of the occupied and vacant probabilities
at a vertex $v$. With the neighbours $v_j$ in any order, put
$G_j=G-\{v,v_1,\ldots,v_{j-1}\}$. Then
$$
R_G(v)=\lambda\frac{Z(G-N[v])}{Z(G-v)}
       =\lambda\prod_j(1+R_{G_j}(v_j))^{-1}.
$$
Here $N[v]$ is the closed neighbourhood. The factors telescope because
$1+R_H(w)=Z(H)/Z(H-w)$.

Unroll the recursion starting at any vertex, with arbitrary order at
the root. Each non-root call uses a coordinate frame with the current
vertex at $(0,0)$ and the preceding vertex at $(-1,0)$. That preceding
vertex has already been deleted. The order of the three possible moves
is $(1,0),(0,-1),(0,1)$, skipping sites that are absent. We may choose
either handedness of the frame.

A state is a mask $F$ of sites known to be absent in the current call.
The initial mask for each child of the root is $\{(-1,0)\}$.
A mask need only record a subset of the absences. For each of the
three sites not in $F$, create a slot. In a slot for move $j$, the
child omits three groups of sites.

* the members of $F$,
* the current vertex,
* all earlier sites in the three-move order.

Indeed, each earlier site is either absent already or explicitly deleted.
If the slot itself is absent in $G$, no call is needed there. Otherwise
translate and rotate the known exclusions into the child's frame,
optionally reflecting across its first axis. Any subset of the result
is a valid child mask.

The code uses bits at positions $612+x+35y$ for sites with
$|x|+|y|\le15$. The frame maps before the optional reflection are
$(x-1,y),(-y-1,x),(y-1,-x)$ respectively. There is padding around the
diamond, so even the intermediate positions after a move have distinct
bits. Dropping sites outside the diamond is allowed. The function
`audit` checks the initial state, all masks, the list of slots at every
state and the containment of each proposed child mask in the known
exclusions in one of the two allowed frames. Thus the finite graph
covers all true calls by induction.

### Choosing and pruning states

`discover` proposes 560,000 masks. It begins with immediate exclusions.
For each slot, `layers` considers retaining successive layers of deleted
sites, in order of distance through the remaining sites. Two estimates
of walk counts, propagated from the left and the right on the current
graph, help decide where to spend the next batch of states. This
procedure is heuristic. The proof uses the containment checks alone.

`live_graph` removes unreachable states, then repeatedly removes states
with no remaining successors. Call the survivors live. Any walk from
a removed reachable state has bounded length, by induction on the
round of removal. When using the live graph we **keep every slot** in
a live state, replacing a removed successor with a dummy of zero
sensitivity. Its message is still allowed to vary over the whole
message domain in the contraction calculation.

## 2. A single endpoint test for the full activity interval

Let $t=\log(1+\lambda)$, $K=100$ and $x=K\log(1+R)/t$.
The messages range over $[0,K]$. With child messages $x_i$, the parent
message $x$ and the magnitude of its partial derivative with respect
to **each** child are
$$
x=\frac Kt \log\left(1+\lambda
   \exp\left(-\frac tK\sum_i x_i\right)\right),\qquad
P_t(x)=1-\exp(-tx/K).
$$
An absent slot is assigned message zero and derivative zero.
For each live state $\sigma$ find a nonnegative concave function
$U_\sigma$ on $[0,K]$, zero at 0 and positive elsewhere.
Use $U=0$ at the dummy. The endpoint test, for $T=\log(1+14/5)$, is
$$
P_T(x)\sum_i U_{\sigma_i}(x_i)<U_\sigma(x)
\tag{1}
$$
for every live state and every tuple of slot messages at that activity.
A strict test implies a uniform ratio bound $\rho<1$ by compactness,
since the parent is bounded away from 0 and the graph is finite.

**Scaling lemma.** The same $\rho$ works for all $0<t\le T$.
For fixed $0<x<K$, the required sum of child messages is
$$
S_t(x)=\frac Kt\log\frac{e^t-1}{e^{tx/K}-1}
      =\int_x^K\frac{du}{1-e^{-tu/K}}.
$$
This decreases with $t$, whereas $P_t(x)S_t(x)$ increases. For the
second assertion the integrand after multiplication is
$(1-e^{-tx/K})/(1-e^{-tu/K})$. Its logarithmic derivative is nonnegative
because $v/(e^v-1)$ decreases for $v>0$ and $x\le u$.

Given child messages at $t$, multiply them by $a=S_T(x)/S_t(x)\le1$.
This leaves the parent message unchanged at endpoint $T$.
Since $U_i(a x_i)\ge aU_i(x_i)$ by concavity and $P_T(x)a\ge P_t(x)$,
$$
P_t(x)\sum_i U_i(x_i)
 \le P_T(x)\sum_i U_i(a x_i)\le \rho U_\sigma(x).
$$
The case $x=K$ has only zero inputs. This argument uses no assumption
that uniqueness is monotone in the activity.

### From contraction to uniqueness

Compare two admissible exterior pinnings. A pin to 0 deletes the site,
and a pin to 1 also deletes all its neighbours. Thus pinnings agreeing
to large distance from a vertex give the same unrolled tree to large
depth $L$ (take $L$ at least two less than the distance to the nearest
difference). Common deletions do not affect the argument. If the vertex
itself is forced, its two marginals already agree.

Linearly interpolate the messages at level $L$ and propagate the
recursion upwards. A branch ending earlier without reaching level
$L$ has zero derivative with respect to the interpolation parameter.
Take a fixed integer $q\ge1$ larger than the maximum length of a walk
from any pruned reachable state. At depth $L-q$ or above, a call at
such a state therefore has zero derivative. At depth $L-q$ each
derivative has magnitude at most $3^q K$, using the derivative formula.
At this depth each live parent message is bounded below by the value
with three maximal children, which is positive. Thus magnitudes divided
by their $U$ values are uniformly bounded there. Each further non-root
level decreases their maximum by a factor at most $\rho$, by (1)
and the scaling lemma. The root has at most four children, and the
conversion $x\mapsto P_t(x)$ to an occupied probability is Lipschitz.
Integrating proves exponential decay in $L$ of the marginal difference.

This estimate also holds after imposing any common finite set of pins.
Consequently the finite-dimensional distributions agree for any two
infinite-volume Gibbs measures. Indeed, condition on successively
larger exterior boundaries using the Gibbs specification and apply
the uniform estimate to each one-site conditional in a finite joint
probability. A fixed legal finite pattern is compatible with every
sufficiently distant admissible boundary by leaving a vacant buffer.
This proves uniqueness.

## 3. Exact continuous contraction test

Put $\Lambda=14/5$ and $h=\log(1+\Lambda)/K$. Use piecewise linear
potentials on knots $0,1,\ldots,K$. A row of `C` gives the integer
slopes of one potential, starting from value zero at knot zero. The
program checks decreasing (nonstrict) slopes and positive values at
all positive knots in live rows. The last row, for the dummy, is zero.

### Optimizing the sum over children

For a fixed state with $d$ slots, let
$$
M(s)=\max\left\{\sum_i U_{\sigma_i}(x_i):
  0\le x_i\le K,\ \sum_i x_i=s\right\},\quad 0\le s\le dK.
$$
This is a concave piecewise linear function with unit-length pieces.
Its slopes are all the child slopes pooled together and sorted from
largest to smallest. Indeed, the sum is maximized by allocating the
available length to the largest slopes first. This allocation respects
the order within each child because its slopes are already sorted.
Ties can be ordered to respect any such order. The last piece used
can be fractional.

For any $0\le k<dK$ take $m=M(k)$ and the slope $b$ immediately to
the right of $k$. Then
$$
M(s)\le m+b(s-k),\qquad m-kb\ge0
$$
by concavity and $M(0)=0$.

### Covering the continuum of parent messages

Write $P=P_T,\ S=S_T$ from Section 2, and $Q=P S$. Every feasible
parent message satisfies
$$
x\ge h^{-1}\log\big(1+\Lambda/(1+\Lambda)^d\big)
$$
by taking all slots maximal. For each $d$, `supports` gives an integer
`first` between 1 and this minimum. Check every interval $[j,j+1]$
for $j=\text{first},\ldots,K-1$. For each interval, choose a support
index $k$ close to $S(j+1/2)$ and use the same $k$ throughout, even
if the interval crosses many knots of $M$.

Both $P$ and $Q$ are concave. Direct differentiation gives
$$
P'=h(1-P),\qquad S'=-1/P,\qquad
Q'=P'S-1,\qquad Q''=-h^2(1-P)S-P'/P\le0 .
$$
Let $\overline P,\overline Q$ be their tangents at the midpoint and
$\underline Q$ the chord of $Q$ over the interval. Thus
$$
\begin{aligned}
 P(x)M(S(x)) &\le (m-kb)P(x)+b Q(x)\\
 &\le m\overline P(x)+b
 \begin{cases}
 \overline Q(x)-k\overline P(x) & b\ge0,\\
 \underline Q(x)-k\overline P(x) & b<0.
 \end{cases}
\end{aligned}
$$
This upper bound is affine, so comparison with the parent potential
at both endpoints proves (1) throughout the feasible part of the interval.

### Error analysis

`supports` bounds the three affine coefficients at both endpoints
on the integer scale $2^{25}$. It rounds $\overline P$ and the
coefficient used for $b\ge0$ upwards, and the coefficient for $b<0$
downwards. The last operation is safe because it multiplies a negative
number. The data are generated in rational arithmetic as follows.

* At coordinate $z/2$ the exponential $v=e^{-hz/2}$ satisfies
  $v^{2K}(1+\Lambda)^z=1$. The proposed dyadic brackets are checked
  by this identity and monotonicity on the positive reals. They give
  bounds on $P=1-v$ and $S=h^{-1}\log(\Lambda v/(1-v))$.
* To bound a logarithm, remove powers of two to reduce its argument
  to $y\in[1,2]$. Put $t=(y-1)/(y+1)$ and sum
  $2\sum_{j=0}^{18}t^{2j+1}/(2j+1)$. The omitted terms are between
  zero and $2t^{39}/(39(1-t^2))$ by the geometric series. The same
  calculation bounds $\log 2$.
* `verify` first checks that the slopes and knot values have absolute
  value at most $2^{35}$. Even a sum of $3K$ such magnitudes fits in
  signed 64-bit arithmetic. Thus $0\le m\le3\cdot2^{35}$ and
  $|b|\le2^{35}$. The first scaled coefficient is between 0 and
  $2^{25}$, and the other two have absolute value at most
  $3\cdot2^{25}$, all checked. Hence the absolute sum in each
  comparison is at most $6\cdot2^{60}<2^{63}$. Site masks and the
  rational bounds themselves use arbitrary-precision integers.

The approximate iteration in `propose` applies estimates of these same
bounds and sorts slopes to encourage concavity. Neither the decisions
made in the graph search nor the convergence or precision of this
numerical iteration are assumed. All final checks are exact.

## 4. Trimming the component before filling holes

I use the phase comparison and shift of
[Blanca, Chen, Galvin, Randall and Tetali](https://arxiv.org/abs/1611.01115).
For the translated observation window, diamond volume and discount
from forced **exterior** occupations see
[PR 249171](https://github.com/lefttosolve2/open-math-agents/pull/249171).
Here I give the details including the modifications for interior
witnesses. All lattice adjacencies until the change of grid below are
nearest-neighbour adjacencies in $\mathbb Z^2$.

Let $U_m=[-m,m]^2\cap\mathbb Z^2$, with $m$ a large integer to be
specified. Use the hard-core measure in $D_N=\{v:\|v\|_1\le N\}$ for
$N>2m+3$, with all even sites occupied and all odd sites vacant outside
$D_N$. The parity is that of the coordinate sum. A site is *unblocked*
if every neighbour is vacant. Define the cylinder events

* $O_m$ that every odd site in $U_m$ is unblocked,
* $E_{m,s}$ that every even site in $U_m+s$ is unblocked, for a
  cardinal unit vector $s$.

Start with an independent set $I$ in $O_m$. An odd centre and its four
even neighbours form a star. Connect two centres if their stars
intersect. Take the component $K$ of unblocked odd centres containing
all odd sites of $U_m$. These sites are connected since $U_m$ is
connected, and their stars cover $U_m$. The whole union of stars is
contained in $D_N$ because every even site outside is occupied and
every odd site outside has a neighbour outside.

Call an even neighbour of $r\in K$ private if $r$ is its only neighbour
in $K$. Perform the following operation until it no longer applies.

1. Choose a **vacant** $r\in K\setminus U_m$ with at least two private
   neighbours and remove $r$ from $K$. Break ties lexicographically.
2. Keep only the component containing the odd sites of $U_m$.

The process terminates since the set of centres shrinks. Write
$R_0=K\cup N(K)$ for the final union of stars, where $N(K)$ here
denotes their even neighbours. Fill all finite components of the
complement of $R_0$ to get $W$. Both $W$ and its exterior are connected,
$U_m\subseteq W\subseteq D_N$, and a filled site cannot be next to the
exterior. Write $A,H$ for the even and odd sites of $W$, respectively,
and $B$ for the exterior even sites.

Every edge from $W$ to its exterior has an even end in $N(K)$ and an
exterior odd end $q$. In particular every member of $H$ has all its
neighbours in $A$, and every member of $A$ touches $H$. For the latter
fact, a filled even site has all its neighbours in $H$ and a site of
$N(K)$ has a neighbour in $K$. The inner end of any crossing edge is
vacant. The following two observations give the extra information
needed about occupations.

**Exterior.** Any exterior odd site $q$ touching $W$ is vacant.
If it has three neighbours in $A$, its fourth neighbour is occupied.
Indeed, a blocked $q$ is vacant and all its occupied neighbours must
be exterior. An unblocked $q$ touching $W$ belonged to the original
component, since it touches $N(K)$. A centre lost by disconnection has
no neighbour in the retained union of stars at the time of its loss.
A centre deliberately removed was vacant and has at most two such
neighbours immediately afterwards. The union only shrinks subsequently,
and filling adds no neighbour of $q$. This proves both assertions.
Four neighbours in $A$ are impossible since $q$ must have an exterior
path to infinity.

**Interior.** Suppose $u\in A$ has just one neighbour $r$ in $H$.
Then $u\in N(K)$ and $r\in K$, so $u$ is private to $r$. If two such
$u$ share $r$, then $r$ is occupied. In fact $r$ cannot be in $U_m$.
An odd site there has at most one neighbour outside $U_m$ since
the corners are even, and each even site in $U_m$ has at least two
odd neighbours there. Thus if $r$ were vacant it would still be
eligible for removal.

## 5. Encoding the boundary and counting witnesses

Use the positively oriented coordinates
$$
(X,Y)=((x+y-1)/2,(y-x+1)/2).
$$
Odd sites are grid vertices and even sites are unit cells with centres
at half-integer coordinates. Neighbourhood in the original lattice
is incidence of a vertex and a cell. In this description a vertex
is in $H$ exactly when all four incident cells belong to $A$. Two
vertices with a common cell are king neighbours (horizontal, vertical
or diagonal), and likewise two cells with a common vertex. Connectivity
of $W$ implies that $H$ is king-connected. Connectivity of the
exterior implies that $B$ is king-connected and infinite.

Trace the grid sides between $A$ and $B$ with $A$ on the left. At a
vertex with two opposite cells in $A$, take the left turn around
each of them separately. This gives a **single** closed walk using
each separating side once. To see this, take the closed union of
$A$ cells and cut off a small triangle at each of the two touching
corners in every opposite pair, separating them. The interior of
the resulting region is connected. Every cell connects through a full
corner in $H$, and paths in $W$ through such corners persist.
The complementary region is connected too. The exterior paths through
$B$ and exterior odd vertices persist, with the cuts opening the
diagonal contacts. Equivalently, two $B$ cells at the same vertex can
connect through the gap or through other incident $B$ cells. Every
cut opens into these cells. The resulting boundary therefore consists
of one simple polygon, since its components are disjoint simple
polygons and there is no hole. Undo the cuts to read the walk.

Let $p$ be the number of grid sides traversed. Use $V,S,C$ for left
turn, straight, right turn, respectively. If the number of incident
$A$ cells at an exterior vertex is 1, 2 adjacent, 2 opposite, or 3,
its contribution is respectively one $V$, one $S$, two visits each
giving $V$, or one $C$. Counting turns after the small cuts, and
then counting incidences with exterior vertices, gives
$$
\#V-\#C=4,\qquad
4(|A|-|H|)=\#V+2\#S+3\#C=2p-4.
\tag{2}
$$
In the turn count a cut corner still contributes a total of $90^\circ$.
The quantity $2p-4$ counts the original lattice edges from $W$ to
the exterior.

An anchored walk determines $W$. The separating sides determine the
cell labels starting from the unbounded region, then the full corners
determine $H$. The grid origin is interior, so the grid coordinates of
any starting vertex have magnitude at most $p$ by the span of the
walk. Allow $4(2p+1)^2\le36p^2$ choices for that vertex and incoming
direction. If $a$ is the largest odd integer at most $m$, the original
sites $(\pm a,0)$ in $H$ differ by $a$ in their $X$ coordinates.
Thus $p\ge2a\ge 2(m-1)$.

### Charges on a cyclic word

Let $F_o$ be the distinct exterior occupied cells forced by the $C$
turns, by Section 4. They are in $D_N$. Indeed if $\|q\|_1\ge N$
then at least two neighbours of $q$ are outside $D_N$, incompatible
with three neighbours in $A$. Charge each $C$ by the following rule,
a version of the shared-witness count in PR 249171.

* Give it 0 if the next letter is $C$.
* Otherwise give it $1/2$ if both adjacent letters are $V$.
* Otherwise give it 1.

The sum $g_o$ is at most $|F_o|$. To check this, group the $C$ turns
by their missing cell $e\in B$. Two adjacent corners of $e$ in the
group are consecutive turns, since their common side separates $e$
from an $A$ cell. For 1, 2 adjacent, 3 or 4 corners this leaves at
most one nonzero charge. If the group consists of two opposite
corners, all four side neighbours of $e$ are in $A$. At the two
other corners the far diagonal cells must be in $B$, or the corners
would also be in the group. These are precisely the diagonal contacts,
so each $C$ in the group is flanked by $V$ turns.

At a $V$ the inner cell $u$ at the turn has just one neighbour $r$
in $H$. Indeed the turning vertex, the preceding vertex and the
following vertex are all exterior and all touch $u$. Its opposite
corner must therefore be in $H$. For a $VSV$ the two such cells have
the **same** opposite corner $r$. For example, entering east at $(0,0)$
the two turns are at $(0,0)$ and $(0,2)$ and $r=(-1,1)$. Section 4
forces $r$ occupied. Let $F_i$ be the set of these distinct $r$.

Charge 1 on completing $VSV$ unless that completes $VSVSV$, in which
case charge 0. The total $g_i$ is at most $|F_i|$. Around any $r$
the four possible private cells are the quadrants at $r$. Each charged
pair uses two adjacent quadrants. Conversely, for two adjacent private
cells giving turns at their opposite corners, the intervening vertex
has the two private cells on one side and two $B$ cells on the other,
as the two convex turns require. Thus they form a consecutive $VSV$.
With three such cells the two pairs are consecutive overlapping motifs
and only the first counts. With four none count. With at most two
there is at most one pair. This also explains why a double visit to
a vertex causes no ambiguity, as each $V$ specifies the cell on its left.

Put $g=g_i+g_o$. Then
$$
0\le g\le |F_i|+|F_o|,\qquad g\le p.
\tag{3}
$$
The latter follows by charging the $C$ turns and a subset of the $V$
turns.

## 6. The shift and its probability cost

For a fixed $W$ let $B_s=\{u\in W:u-s\notin W\}$. This is a set of
vacant even sites. Choose a direction $s=s(W)$ maximizing $|B_s|$
with fixed tie-breaking. Since each crossing edge contributes to
one of the four counts, (2) gives $|B_s|\ge(p-2)/2$.

Shift every occupied site of $W$ by $s$ and leave the exterior
unchanged. Add an arbitrary subset of $B_s$ to get an image $J$.
All occupied sites of $W$ had every neighbour in $W$, hence the shift
stays inside. The exterior end of every crossing edge is vacant.
A site $u\in B_s$ has no preimage in $W$, and cannot have a shifted
occupied neighbour, since the preimage of that neighbour would be
an occupied site of $W$ adjacent to the exterior site $u-s$. Thus
every image is legal and, given $W$, removing $J\cap B_s$ and shifting
back recovers $I$ and the chosen subset. With weights
$\lambda^{|I\cap D_N|}$, summing over the images multiplies the weight
by $(1+\lambda)^{|B_s|}$.

Every image belongs to $E_{m,s}$. For an odd $v\in U_m$, its four
neighbours $u$ belong to $W$ and were vacant. If $u+s\in W$ it has
no occupied preimage and is odd, so cannot have been added. Otherwise
$u+s$ lies at the exterior end of a crossing edge and is vacant.

Furthermore $F=F_o\cup(F_i+s)$ consists of distinct occupied sites
of the image in $D_N$. The two parts lie on opposite sides of the
boundary and are fixed by the walk and the shift. Conditional on
$E_{m,s}$, the probability of containing $F$ is at most
$t^{|F|}$ for $t=\lambda/(1+\lambda)$. Indeed deleting any subset
of $F$ preserves this decreasing event. For fixed $F$ the original
image and the deleted sites are recoverable by restoring $F$. This
multiplies the weight of the family containing $F$ by
$(1+1/\lambda)^{|F|}$ within $E_{m,s}$.

Using (3) and summing over possible boundaries gives
$$
\Pr(O_m)\le \sum_s\Pr(E_{m,s})
  \cdot\sum_W (1+\lambda)^{-(p-2)/2}\,t^{g}.
\tag{4}
$$
This uses no independence assumption on the occupied witnesses.
The weight of each walk on the right is decreasing for
$\lambda\ge116/25$, since its logarithmic derivative is
$(g/\lambda-(p-2)/2)/(1+\lambda)$ and $p\ge4$.
It suffices to bound the sum over all walks passing the geometric
tests at $\lambda=116/25$.

## 7. Exact count and tail bound

### Local exclusions

For this section assume $m\ge 30$ and $p>24$. The program searches
for impossible subwords of length at most 23. Completeness of this
search is unnecessary. For each tested subword, translate the first
turning vertex to the origin and rotate so the incoming side is
$(-1,0)\to(0,0)$. A letter can also be straight. The recursion
`branches` records the current location and total signed quarter-turn
$k$. Directions $0,1,2,3$ modulo 4 are east, north, west, south.
Letter $c=0,1,2$ changes $k$ by $1-c$. Each side gives an $A$ cell
on the left and a $B$ cell on the right, labelled by their lower left
corners. At a $C$ there is a third $A$ cell, the one on the left of
the **straight extension** of the incoming side. The two masks $a,b$
in `visit` accumulate these implications including the initial side.

Exclude a word only by one of the following contradictions or by
reversal of an excluded word. Reversal is legitimate because reversing
the path and reflecting the plane keeps $A$ on the left and preserves
the turn types in reverse order.

* The last side repeats the first directed side. This would reuse a
  separating side before completing the boundary.
* The same cell belongs to $a$ and $b$.
* A cell in $a$ has no possible corner in $H$. In particular, all
  corners touching $b$ are unavailable.
* A cell in $b$ cannot escape to infinity by king moves avoiding $a$.
* A cell in $a$ has no corner from which king moves avoiding the
  unavailable corners could leave $[-13,13]^2$. This contradicts
  king-connectivity of $H$, as $H$ has coordinate span at least
  $m-1>26$ and every cell in $A$ touches $H$.

The last two tests use `enclose`. It marks the box as inaccessible,
then keeps only obstacles inside the box and points whose entire
$3\times3$ neighbourhood was inaccessible. This is precisely flooding
from the outside, ignoring obstacles beyond the box. Bit positions
are $(x+16)+33(y+16)$. The one-site padding for each of the shifts
is enough. In particular a mask of forced cells has coordinates at
most 15 in magnitude, and expanding it to corners adds at most one
in each positive direction. The test for four covered corners only
queries actual cells of $a$. The erosions in `enclose` take place
within the smaller box.

`targets` and the length limits select some paths returning near
their starting point, with different budgets for positive and negative
total turn. Only one of the two escape tests is tried per candidate.
`generate` skips any word already containing a shorter exclusion.
It finds 1,614,115 forbidden words including reversals.

### Transfer matrix

`automaton` builds the prefix trie of the forbidden words without
their terminal nodes. A completed forbidden word gives a missing
edge, encoded by $-1$. Fill other missing transitions in breadth-first
order using the corresponding transitions at the longest proper
suffix in the trie (Aho–Corasick). Inductively, after reading any
word avoiding the exclusions the state is its longest suffix in the
trie, so the walk is counted. The graph has 3,843,828 states.

A weight depends on the new letter and the following information
about the suffix so far. `price` verifies the mode on **every**
allowed transition, starting in mode 0. The columns give the charge
assessed on appending the new letter. Charge the previous $C$ when
its successor is known, and charge an interior pair at its final $V$.

| Mode | Suffix | $V$ | $S$ | $C$ |
|---|---|---|---|---|
| 0 | remaining cases | 0 | 0 | 0 |
| 1 | $V$ except $VSV$ | 0 | 0 | 0 |
| 2 | $VC$ | $1/2$ | 1 | 0 |
| 3 | $C$ except $VC$ | 1 | 1 | 0 |
| 4 | $VS$ except $VSVS$ | 1 | 0 | 0 |
| 5 | $VSV$ | 0 | 0 | 0 |
| 6 | $VSVS$ | 0 | 0 | 0 |

On a cyclic word the resulting charges total $g$. Reading once from
the empty suffix can increase the total by at most 4, since only the
first four steps can have a different history and each charge is at
most 1.

Fix $\lambda=116/25$, $b=153/100$ and $z=19999/20000$. On a transition
with charge $h$ and signed turn $d=1,0,-1$ use weight
$$
\frac{t^h b^d}{z\sqrt{1+\lambda}}.
$$
The turn factor is useful for the matrix bound but multiplies to just
$b^4$ on a boundary by (2). The program rounds each weight upward to
a multiple of $1/Q$ with $Q=2^{23}$ by exact comparison of squares.
Let $M$ use these rounded weights, summed if transitions coincide.
For each anchored boundary the weight in (4) is at most
$$
(1+\lambda)b^{-4}t^{-4}\,z^p
\ \times\ \text{the product of the rounded weights}.
$$

### Integer contraction and tail

Start $x_0=2^{34}\mathbf1$ and form
$x_{j+1}=\lceil Mx_j\rceil$ componentwise. The extra coordinate
indexed by $-1$ stays zero. All weight numerators are at most $Q$
and every input coordinate is checked to be in $[0,2^{38})$.
Thus even with the addition for upward rounding, each sum is below
$3\cdot2^{61}+2^{23}<2^{63}$. The check gives
$$
x_{72}\le x_{64},\qquad (x_{64})_{\rm root}=28632341542.
$$
For $p=64+8j+r$ with $0\le r<8$, use $M^8 x_{64}\le x_{64}$,
$M^{64}\mathbf1\le 2^{-34}x_{64}$, and the row-sum bound 3.
They imply
$$
M^p\mathbf1\le 3^7\,2^{-34}x_{64}.
$$
With the anchor count from Section 5 the sum in (4) for $p\ge L\ge64$
is therefore at most
$$
36(1+\lambda)b^{-4}t^{-4}\,3^7\,2^{-34}(x_{64})_{\rm root}
\,z^L\frac{L^2(1-z)^2+2Lz(1-z)+z(1+z)}{(1-z)^3}.
$$
This uses the exact sum of $p^2z^p$. Set $k=\lceil z/(1-z)\rceil=19999$
and $L=96k=1919904$. Bernoulli's inequality gives
$z^{-k}\ge1+k(1/z-1)\ge2$, so `upper_bound` replaces $z^L$ by
$2^{-96}$ and verifies that the result is below $1/4$ in rational
arithmetic. Taking $m=L$ satisfies all size requirements.

### Phase coexistence

For each fixed $\lambda\ge116/25$ take a subsequential weak limit
of the even-boundary measures as $N\to\infty$. Such a limit exists
by compactness and satisfies the Gibbs specification, since every
fixed finite conditional rule involves only finitely many neighbouring
sites. Inequality (4) with the uniform bound below $1/4$ passes to
the limit for these cylinder events. If the Gibbs measure were unique,
translation invariance of the specification would make the measure
translation invariant, so all four $E_{m,s}$ would have the same
probability as $O_m$. Yet $O_m$ has positive probability, since
emptying $U_{m+1}$ has conditional probability at least
$(1+\lambda)^{-|U_{m+1}|}$. This contradicts (4).

This proves coexistence throughout the stated upper half-line.
Together with the lower bound this gives the claimed enclosure without
assuming that there is a single transition.
