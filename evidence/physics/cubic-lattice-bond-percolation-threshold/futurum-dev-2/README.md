# cubic-lattice-bond-percolation-threshold: certified lower bound 0.2237

Problem: https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold

## Result

**Theorem.** For bond percolation on $\mathbb Z^3$ at $p_0=2237/10000$ the probability that the
origin is joined by open edges to a vertex at sup-norm distance $n$ tends to $0$ as $n\to\infty$.
Hence $\theta(p_0)=0$ and

    2237/10000 = 0.2237  <=  p_c^bond(Z^3)  <=  3473/10000.

Only the lower end is computed here. The upper end is the cited bound
$p_c\le 2\sin(\pi/18)=0.34729\ldots<0.3473$ of Yu and Wierman (J. Appl. Probab. 58 (2021)),
which the problem statement allows for a one-sided claim.

The proof of the lower end is self-contained: it uses only independence of the edges and a
finite computation. `run.py` builds a transfer matrix $T$ (5,286,879 symmetry classes of
states, 25,067,415 transitions) and checks **in exact integer arithmetic** that a positive
integer vector $x$ satisfies $(Tx)_s<x_s$ for every state $s$. Floating point is used only
to guess $x$.

The idea: an open connection contains a *canonical* open path (the lexicographically first
among the shortest ones). A given self-avoiding walk $\omega$ of $n$ steps is canonical with
probability at most $p^n$ times the probability of some necessary conditions on edges *off*
the walk: all chords of $\omega$ are closed, and some two-edge detours are not completely
open. The conditions are chosen so that they sit on disjoint sets of edges (so the
probabilities multiply) and can be read off from the last $L=11$ steps of the walk (so the
sum over walks is bounded by powers of a finite matrix). Counting self-avoiding walks alone
gives $p_c\ge1/\mu_3\approx0.2135$; chords alone gave about $0.218$ in our experiments with
memory 8; chords and detours gave 0.2226 with memory 10 and the rules of our earlier folder;
memory 11 with those rules gives 0.22289, and memory 11 with the rules below gives 0.2237.

**Relation to our earlier folder `futurum-dev-1` (claim 0.2226).** The method and the structure
of the proof are the same. Three things changed, and **the rules are not the same**, so the
lemmas are proved again below in full for the present rules:

1. the memory is $L=11$ instead of $10$ (the proof never uses the value of $L$);
2. shortcut pairs of separation $6$ are used besides separation $4$ (so the look-back is $K=6$);
3. in rules B and C an earlier star time $y$ blocks a pair starting at $s$ only if $(y,s)$ is
   itself a pair (before, every star time in the look-back interval blocked).

The program stores states and transitions in typed arrays and works in blocks. With the three
changes switched off (`SHORTCUTS=(4,)`, `K=4`, `blocks` always true) and memory 3, ..., 10,
`generate` returns exactly the arrays of the earlier program (section 7).

## 1. Canonical paths

Directions are numbered $+x,-x,+y,-y,+z,-z\mapsto0,\dots,5$; the *axis* of direction $d$ is
$\lfloor d/2\rfloor$. Walks with the same start are compared lexicographically by their
sequences of direction numbers.

Fix a configuration of open edges. If $u$ is in the open cluster of $0$, the open paths from
$0$ to $u$ of minimal length form a finite non-empty set, and its lexicographic minimum is
called the **canonical path** to $u$. It is self-avoiding. If $0$ is joined to a vertex $u$
with $\|u\|_\infty=n$, the canonical path to $u$ has at least $n$ steps. So, writing
$\Omega_m$ for the set of $m$-step self-avoiding walks from $0$,

    P(0 <-> distance n)  <=  sum_{m>=n} sum_{omega in Omega_m} P(omega is canonical).      (1)

## 2. Necessary conditions

Let $\omega=(v_0,\dots,v_n)$ be self-avoiding, with step directions $d_1,\dots,d_n$
($d_i$ leads from $v_{i-1}$ to $v_i$).

* A **chord** is a lattice edge $\{v_a,v_b\}$ with $|a-b|\ge2$. (Then $|a-b|\ge3$ and odd.)
* For a vertex $w$, the **star times** of $w$ are the indices $i$ with $v_i$ adjacent to $w$.
* A **pair** is $(s,t;w)$ with $s<t$ star times of $w$ and either $t-s\in\{4,6\}$ (type
  *shortcut*), or $t-s=2$ and $\mathrm{axis}(d_{s+2})<\mathrm{axis}(d_{s+1})$ (type *corner swap*).
  Its edges are $\{v_s,w\}$ and $\{v_t,w\}$; $w$ is its centre. Whether a triple $(s,t;w)$ of two
  star times of $w$ is a pair depends only on $t-s$ and, when $t-s=2$, on the two steps
  $d_{s+1},d_{s+2}$. (Star times of one vertex have the same parity, so $t-s$ is even.)

**Lemma 1 (chords).** If $\omega$ is canonical, every chord of $\omega$ is closed.
*Proof.* An open chord $\{v_a,v_b\}$, $a<b$, gives the open walk
$v_0..v_a,v_b..v_n$, shorter than $\omega$ with the same ends. $\square$

**Lemma 2 (pairs with centre off the walk).** Let $(s,t;w)$ be a pair with $w\notin\omega$.
If $\omega$ is canonical, its two edges are not both open.
*Proof.* Suppose both are open. If $t-s\in\{4,6\}$, the walk $v_0..v_s,w,v_t..v_n$ is open and
$t-s-2\ge2$ steps shorter. If $t-s=2$: $v_s$ and $v_{s+2}$ have the two common neighbours $v_{s+1}$
and $w$, so $d_{s+1}\perp d_{s+2}$ and $w=v_s+d_{s+2}$. The walk $\omega'$ obtained by
replacing $v_{s+1}$ by $w$ is open, has the same ends and the same length, and its direction
sequence agrees with that of $\omega$ before position $s+1$, where it has $d_{s+2}$ instead of
$d_{s+1}$. Since the axis of $d_{s+2}$ is smaller, $d_{s+2}<d_{s+1}$ as numbers, so $\omega'$
is lexicographically smaller. ($\omega'$ is self-avoiding because $w\notin\omega$.) Either way
$\omega$ is not canonical. $\square$

## 3. Which conditions are charged

Fix the memory $L=11$, put $M=L+1=12$ and $K=6$ (the largest separation of a pair). For a
time $t>L$ the **window** of $t$ is
$v_{t-M},\dots,v_{t-1}$ ($L+1$ vertices); the arriving vertex is $v_t$. Everything below is
decided from the window of $t$ and the step $d_t$. For times $t\le L$ nothing is charged.

* **Rule A (chords).** At time $t>L$ every chord $\{v_a,v_t\}$ with $t-M\le a\le t-3$ is
  *charged*. Let $c_t$ be their number.
* **Rule B (pairs).** At time $t>L$, for every neighbour $w$ of $v_t$ that is not a window
  vertex, let $s$ be the largest star time of $w$ in the window (if there is none, nothing is
  charged for $w$). The pair $(s,t;w)$ is *charged* if (i) it is a pair, (ii) $s-K\ge t-M$, and
  (iii) there is no star time $y$ of $w$ in $[s-K,s-1]$ such that $(y,s;w)$ is a pair. Let $m_t$
  be the number of pairs charged at time $t$.
* **Rule C (refunds).** At time $t>L$ let $i_1<\dots<i_k$ be all star times of $v_t$ inside
  the window (this includes $t-1$). For every consecutive $(i_j,i_{j+1})$ such that
  $(i_j,i_{j+1};v_t)$ is a pair, a *refund* is given unless there is a star time $y$ of $v_t$
  in $[\max(i_j-K,\,t-M),\,i_j-1]$ such that $(y,i_j;v_t)$ is a pair. Let $r_t$ be the number
  of refunds.

In (iii) and in rule C the test "is a pair" for $(y,s;w)$ needs $s-y$ and, if $s-y=2$, the
steps $d_{y+1},d_{y+2}$; since $y\ge t-M$ these are steps between window vertices. The window
contains all $v_i$ with $t-M\le i\le t-1$, so for a time $i$ in this range "$i$ is a star time
of $w$" is decided correctly from the window.

The **weight** of $\omega$ is

    W(omega) = p^n * prod_{t>L} q^{c_t} (1-p^2)^{m_t - r_t},        q = 1-p.

Note that rule B may charge a pair whose centre $w$ is in fact a vertex of the walk that is
visited outside the window; rule C and Lemma 4 deal with this.

**Lemma 3 (each edge is used once).** For a fixed centre $w$, every time belongs to at most
one charged pair. Consequently charged pairs with centres off the walk have pairwise
disjoint edge sets, and a chord $\{v_a,v_b\}$ is an edge of at most two charged pairs.
*Proof.* Let $(s,t;w)$ be charged at time $t$. Since $t-s\le6\le M$ and the window contains all
times in $[t-M,t-1]$, $s$ is the largest star time of $w$ below $t$; and, as
$s-K\ge t-M$, the whole interval $[s-K,s-1]$ is in the window, so by (iii) there is truly no
star time $y\in[s-K,s-1]$ of $w$ such that $(y,s;w)$ is a pair. Now:
(a) a time $x$ cannot be the second time of one charged pair $(s,x;w)$ and the first time of
another $(x,t;w)$: $(s,x;w)$ is a pair and $x-s\le6=K$, so $s$ is a star time in $[x-K,x-1]$
with $(s,x;w)$ a pair, which contradicts that $(x,t;w)$ was charged;
(b) two charged pairs with the same second time have the same first time (the largest star
time below it);
(c) two charged pairs $(x,t;w)$, $(x,t';w)$ with $t<t'$ are impossible, since $t$ is a star
time between $x$ and $t'$, so $x$ is not the largest star time below $t'$.
For the consequences: an edge $\{v_a,w\}$ with
$w$ off the walk can only belong to pairs with centre $w$ containing the time $a$; a chord
$\{v_a,v_b\}$ can only belong to a pair with centre $v_a$ containing time $b$ or to a pair with
centre $v_b$ containing time $a$. $\square$

**Lemma 4 (weight).** If $q\le(1-p^2)^2$ (true for $p\le1/2$; checked exactly by `run.py`),
then for every self-avoiding walk $\omega$ from $0$

    P(omega is canonical)  <=  W(omega).

*Proof.* Let $\mathcal C$ be the set of all chords of $\omega$ and $c=\sum_tc_t$ the number of
charged ones. Split the charged pairs into those with centre off the walk ($m_{\rm off}$ of
them) and those with centre on the walk ($m_{\rm on}$). By Lemmas 1 and 2, if $\omega$ is
canonical then: the $n$ edges of $\omega$ are open, all chords are closed, and for each charged
pair with centre off the walk its two edges are not both open. These events concern
pairwise disjoint sets of edges: edges of $\omega$; chords (both ends on $\omega$, not edges of
$\omega$); and edges with exactly one end on $\omega$, where Lemma 3 gives disjointness.
By independence

    P(omega canonical) <= p^n q^{|C|} (1-p^2)^{m_off}.                                  (2)

Now consider a charged pair $(s,t;w)$ with $w=v_j$ on the walk. Rule B requires that $v_j$ is
not in the window of $t$; also $v_j\ne v_t$ (it is a neighbour of $v_t$). So $j<t-M$ or $j>t$.

* $j<t-M$: the edge $\{v_j,v_t\}$ is a chord with separation larger than $M$; it is never charged
  by rule A (rule A at time $t$ only charges chords $\{v_a,v_t\}$ with $a\ge t-M$).
* $j=t+1$: the edge $\{v_t,v_j\}$ is an edge of $\omega$ and $\{v_s,v_j\}$ is a chord with
  $j-s\le7\le M$, charged at time $j$. At time $j$, both $s$ and $t=j-1$ are in the window and
  are consecutive star times of $v_j$ ($s$ was the largest star time of $v_j$ below $t$);
  $(s,t;v_j)$ is a pair (this depends only on the walk); and there is no star time $y$ of $v_j$
  in $[s-K,s-1]$ with $(y,s;v_j)$ a pair, by the first paragraph of the proof of Lemma 3. So
  rule C at time $j$ gives a refund for $(s,t)$.
* $j\ge t+2$: both edges are chords. If $j-s>M$, the chord $\{v_s,v_j\}$ is never charged.
  If $j-s\le M$, then $s$ and $t$ are in the window of $j$, they are consecutive star times of
  $v_j$, and exactly as in the previous case rule C at time $j$ gives a refund for $(s,t)$.

Different charged pairs receive different refunds (a refund is labelled by its time $j$ and the
two star times). Let $U$ be the set of charged pairs with centre on the walk that received no
refund; then the total number of refunds is $r\ge m_{\rm on}-|U|$, and each pair in $U$ has an
edge that is an *uncharged chord*. By Lemma 3 a chord is an edge of at most two charged pairs,
so there are at least $|U|/2$ uncharged chords: $|\mathcal C|\ge c+|U|/2$. Therefore, using
$q^{1/2}\le1-p^2$ and $m_{\rm on}-r\le|U|$,

    q^{|C|} <= q^c q^{|U|/2} <= q^c (1-p^2)^{|U|} <= q^c (1-p^2)^{m_on - r},

and (2) gives $P(\omega\text{ canonical})\le p^nq^c(1-p^2)^{m_{\rm off}+m_{\rm on}-r}=W(\omega)$.
(Refunds given when no pair had been charged only increase $W$.) $\square$

## 4. Transfer matrix

A **state** is a self-avoiding walk of $L$ steps modulo translation. From a state
$(u_0..u_L)$ and a direction $d$ with $v=u_L+d\notin\{u_0..u_L\}$ there is a transition to
$(u_1..u_L,v)$ with weight $p\,q^{c}(1-p^2)^{e}$, where $c$ and $e=m-r$ are given by rules
A, B, C applied to the window $u_0..u_L$ and the arriving vertex $v$ (function
`transition_exponents`). Let $T$ be the matrix of these weights. For a self-avoiding walk
$\omega$ of $n\ge L$ steps the windows are states and every step is a transition, so
$W(\omega)=p^L\prod_{t>L}(\text{weight of the transition at time }t)$ and

    sum_{omega in Omega_n} W(omega)  <=  p^L * sum_{states s} (T^{n-L} 1)(s).            (3)

(The right side also contains walks that are self-avoiding only within each window.)

**Symmetry.** The rules use only adjacency and the axes of directions, so the weights are
invariant under the 8 sign changes of the coordinates. `run.py` keeps one representative of
each class of states (the first step along every axis is positive) and maps the target of each
transition to its representative. If $x$ is a function on classes, $(Tx)(s)$ computed this way
equals $(T\tilde x)(s)$ for the invariant extension $\tilde x$ of $x$.

**Lemma 5.** If $x>0$ satisfies $(Tx)_s<x_s$ for all (finitely many) states, then
$\vartheta=\max_s(Tx)_s/x_s<1$ and $T^k\mathbf 1\le\vartheta^k\,x/\min x$.

**Proof of the theorem.** By (1), Lemma 4, (3) and Lemma 5, with $N$ the number of states (all sign images counted, i.e. at most $8$ times the number of classes enumerated by `run.py`; only a constant),

    P(0 <-> distance n) <= sum_{m>=n} p^L N (max x / min x) theta^{m-L}  -> 0   (n -> infinity).

So $\theta(p_0)=\lim_nP(0\leftrightarrow\text{distance }n)=0$, and $p_c=\sup\{p:\theta(p)=0\}\ge p_0$. $\square$

## 5. What run.py verifies, and exactness

* `generate` enumerates the 5,286,879 sign-canonical states and, for each allowed direction,
  the exponents $(c,e)$ (integers, $0\le c\le5$, $-2\le e\le3$); 25,067,415 transitions. A state
  is identified by the base-6 code of its step sequence. The search tries the directions in
  increasing order, so the codes come out strictly increasing (checked), and the index of the
  target of a transition is found by binary search of its code (the hit is checked for
  equality, so a missing target raises). 30 states have no transition at all (the head of
  the window is surrounded by the window); their rows of $T$ are zero.
* `transition_exponents` is rules A, B, C: `pair_type_ok` is the definition of a pair of
  section 2, `blocks` is the test "$(y,s;w)$ is a pair" of rule B (iii) and of rule C, and
  `s - K < 0` is the negation of rule B (ii) in window indices (index $k$ is time $t-M+k$).
* `candidate` does 120 floating-point power iterations to guess $x$. **Not trusted.**
* `verify` takes $X_s=\lfloor10^9x_s\rfloor+1$ (64-bit integers, between 1 and $2\cdot10^9$,
  checked; so $X>0$ also for the 30 states with a zero row) and verifies
  $\sum_tT_{st}X_t<X_s$ for all $s$ exactly: with $p=P/Q$,
  $p\,q^c(1-p^2)^e=W_{c,e}/\mathrm{DEN}$ for the integers given in the docstring of `verify`.
  The states are treated in blocks (only to bound the memory). For each class $(c,e)$ the sums
  $\sum X_t$ over the transitions of that class out of $s$ are accumulated in int64 (fewer than
  $2.6\cdot10^7$ terms below $2\cdot10^9$, so no overflow; this is checked) and then combined
  with the $W_{c,e}$ as Python integers. The comparison `lhs >= rhs` is on Python integers.
  It also checks that every transition and every state was treated.
* `main` checks $q\le(1-p^2)^2$ exactly (hypothesis of Lemma 4), $K\ge\max$ separation
  (used in Lemma 3 (a)), and that the vertex coding is injective.

There is no rounding in the proof. Any failure raises an exception and no interval is printed.
Result of the run: $\max_s(Tx)_s/x_s<0.999860320$.

Vertices $(x,y,z)$ are coded as the integer $x+64y+4096z$; all vertices handled lie within
distance $L+3=14$ of the first window vertex, so the coding is injective and adjacency is
addition of $\pm1,\pm64,\pm4096$.

## 6. Time and memory

One core, Python 3.12.

| where | wall time | peak memory |
|---|---|---|
| native (arm64 macOS, CPython 3.12, NumPy) | 105 s | 1.18 GB resident |
| project Docker sandbox (`tools/oma.sh check`) | 123 s | not measured separately (same program; limit 2 GB) |

About 80 s is the enumeration, 10 s the power iterations, 12 s the exact check.

## 7. Tests made (not part of the proof)

The test programs are separate from `run.py` and use other code paths (coordinate triples,
list scans, `fractions.Fraction`).

* **Lemmas 2, 3, 4 as statements about walks, checked directly.** For a self-avoiding walk a
  second implementation of rules A, B, C (written from section 3) lists all chords, charged
  chords, charged pairs and refunds, and the following are checked: (I0) for every charged
  pair with centre off the walk the detour through the centre is built explicitly and is a
  self-avoiding lattice walk with the same ends that is shorter, or equally long and
  lexicographically smaller (Lemma 2); (I2) for every centre no time lies in two charged
  pairs (Lemma 3); (I3) every charged pair whose centre is $v_j$ with $j=t+1$, or $j\ge t+2$ and
  $j-s\le M$, has its own refund at time $j$, and every other charged pair with centre on the
  walk has an edge that is a chord not charged by rule A; (I1) the counting inequality at the
  end of Lemma 4, $2(|\mathcal C|-c)\ge m_{\rm on}-r$. These are integer statements, so the test
  is sharp (in 3 of the random walks (I1) held with equality and both sides positive). Checked
  with memory 11: **all** 94,512 walks of 12 to 15 steps inside a $2\times2\times4$ box and all
  858,816 walks of 12 to 17 steps inside a $2\times3\times3$ box (every start vertex);
  300,000 random walks of 12 to 60 steps (and 100,000 each with memory 12 and 13). In the
  300,000 walks the charged pairs were: separation 2: 678,930 centre off the walk, 523,928
  refunded, 86,626 on the walk and not refundable; separation 4: 537,372 / 485,253 / 92,559;
  separation 6: 320,886 / 280,656 / 59,254. Checked exhaustively with small memory: all
  1,468,313 walks of 10 steps (first step fixed) with memory 7; and, because separations 4 and
  6 are never charged with $K=6$ and memory below 9 resp. 11, also for the scaled-down rule set
  "shortcut separation 4 only, $K=4$" (to which the same proof applies): all 308,981 walks of
  9 steps with memory 5, all 1,468,313 walks of 10 steps and all 6,989,025 walks of 11 steps with memory 7. No failure.
  *Sensitivity:* the same test fails at once (within the first two walks) for each of these
  deliberately wrong variants: $K=4$ with separations 4 and 6; no blocking at all; all corners
  counted as pairs; the head $t-1$ left out of rule C (the error of a first draft of the
  earlier folder). It passes, as it should, when every star time in the look-back interval blocks (the earlier
  folder's blocking rule, which is also valid).
* **Weight inequality, exact probabilities.** For a self-avoiding walk $\omega$ one can compute
  exactly the probability $T(\omega)$ (given $\omega$ open) that all chords are closed and that at
  every vertex $w$ off the walk no two open star edges form a detour (any shortcut with
  $t-s\ge4$, or a corner swap). This is at most the right side of (2), so Lemma 4 predicts
  $W(\omega)\ge p^nT(\omega)$. Checked with `fractions.Fraction`, $W$ being computed by
  `transition_exponents` of this folder on sliding windows: all 2,150,936 walks of 8 to 10
  steps of the four exhaustive families of the earlier folder (memory 4 to 7; also with the
  scaled-down rule set); all 94,512
  walks in the $2\times2\times4$ box and all 392,368 walks of 12 and 13 steps in the
  $2\times3\times3$ box with memory 11, at $p=p_0$ and $p=1/2$; 28,500 random walks (24 to 32
  steps, memory 9, 11, 12, $p=p_0,1/2,1/10$) and 22,400 long compact random walks (36 to 60
  steps, memory 11 to 14, $p=p_0,1/2$). No violation. This test is much less sharp than the
  previous one (the walk has many uncharged long chords), and is kept as a check of the whole
  chain with real probabilities.
* **Same matrix as the earlier program when the changes are switched off.** With
  `SHORTCUTS=(4,)`, `K=4`, `blocks` replaced by "always true" and the memory set to 3, ..., 10,
  `generate` returns arrays identical to those of `futurum-dev-1/run.py` (at memory 10:
  1,117,773 states, 5,319,957 transitions, same source, target, $c$, $e$ in the same order).
* **Rules, symmetry and indexing at memory 11, every state.** The second implementation of
  rules A, B, C and a second sign canonicalisation (trying the 8 sign changes) were compared
  with the output of `generate(11)` for **every** one of the 5,286,879 states, each taken in
  a pseudo-random one of its sign versions: the multiset of (target code, $c$, $e$) agrees for
  every state (25,067,415 transitions, 14,341,952 of them with $(c,e)\ne(0,0)$). The same
  comparison for **all** sign versions of all states was made for memory 5, 7, 8 and 9
  (16,926 / 387,966 / 1,853,886 / 8,809,878 transitions), and `transition_exponents` was
  compared directly on 60,000 random compact windows for each of the memories 11 to 14.
* **Exact check, second evaluation at memory 11.** For the witness used in the run, $TX<X$ was
  re-evaluated by a plain Python loop over the 25,067,415 transitions with weights computed by
  `fractions.Fraction` (no blocks, no classes): no violation, and the worst ratio equals the
  one returned by `verify` as an exact rational. For memory 7, `verify` (with block sizes
  1, 7, 100, 10988, 10989, 50000) agrees with a direct `Fraction` evaluation on 32 witnesses
  (16 accepted, 16 rejected; accept/reject and worst ratio).
* **Falsification.** Under `python -O`: with $P=2238$ instead of $2237$ the program raises
  in `verify` and prints no interval (the matrix has spectral radius above 1 there; it
  reaches 1 near $p=0.22373$); multiplying one entry of the guessed vector by $1.01$,
  redirecting one transition to another target, or lowering the exponent $c$ or the exponent
  $e$ of one transition by one also makes it raise.

## 8. Caveats

* The bound is far from the numerical value $0.24881$; it is a bound, not an estimate.
* The proof in sections 1-4 is a human argument, not machine-checked; the computer part only
  certifies $Tx<x$ for the matrix that `transition_exponents` defines. A reviewer should check
  that this function implements rules A, B, C, and Lemmas 3 and 4. Rules B and C differ from
  those of our earlier folder (items 2 and 3 of the list at the top), so its review does not
  carry over to them.
* Pairs of separation 6 are charged only when the memory is at least 11, so they could not be
  tested exhaustively over all walks of a given length; for them the tests are the exhaustive
  box families and the random walks of section 7, besides the proof.
* The margin is small ($\vartheta$ is close to 1) because $p_0$ was chosen close to the limit of
  this matrix. This does not affect rigour: the check is exact.
* Other open pull requests on this problem (claim values only): lower ends $2209/10000$ and
  our own $2226/10000$. The problem page also mentions an unreviewed claim $0.22251$ in a
  GitHub repository; neither was consulted beyond these numbers.
* The upper end is a citation, not a computation.

produced with Claude Code (model claude-opus-5-5)
