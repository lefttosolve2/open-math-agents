# cubic-lattice-bond-percolation-threshold: certified lower bound 0.2226

Problem: https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold

## Result

**Theorem.** For bond percolation on $\mathbb Z^3$ at $p_0=1113/5000$ the probability that the
origin is joined by open edges to a vertex at sup-norm distance $n$ tends to $0$ as $n\to\infty$.
Hence $\theta(p_0)=0$ and

    1113/5000 = 0.2226  <=  p_c^bond(Z^3)  <=  3473/10000.

Only the lower end is computed here. The upper end is the cited bound
$p_c\le 2\sin(\pi/18)=0.34729\ldots<0.3473$ of Yu and Wierman (J. Appl. Probab. 58 (2021)),
which the problem statement allows for a one-sided claim.

The proof of the lower end is self-contained: it uses only independence of the edges and a
finite computation. `run.py` builds a transfer matrix $T$ (1,117,773 symmetry classes of
states, 5,319,957 transitions) and checks **in exact integer arithmetic** that a positive
integer vector $x$ satisfies $(Tx)_s<x_s$ for every state $s$. Floating point is used only
to guess $x$.

The idea: an open connection contains a *canonical* open path (the lexicographically first
among the shortest ones). A given self-avoiding walk $\omega$ of $n$ steps is canonical with
probability at most $p^n$ times the probability of some necessary conditions on edges *off*
the walk: all chords of $\omega$ are closed, and some two-edge detours are not completely
open. The conditions are chosen so that they sit on disjoint sets of edges (so the
probabilities multiply) and can be read off from the last $L=10$ steps of the walk (so the
sum over walks is bounded by powers of a finite matrix). Counting self-avoiding walks alone
gives $p_c\ge1/\mu_3\approx0.2135$; chords alone gave about $0.218$ in our experiments with
memory 8; chords and detours with memory 10 give 0.2226.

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
* A **pair** is $(s,t;w)$ with $s<t$ star times of $w$ and either $t-s=4$ (type *shortcut*), or
  $t-s=2$ and $\mathrm{axis}(d_{s+2})<\mathrm{axis}(d_{s+1})$ (type *corner swap*). Its edges are
  $\{v_s,w\}$ and $\{v_t,w\}$; $w$ is its centre.

**Lemma 1 (chords).** If $\omega$ is canonical, every chord of $\omega$ is closed.
*Proof.* An open chord $\{v_a,v_b\}$, $a<b$, gives the open walk
$v_0..v_a,v_b..v_n$, shorter than $\omega$ with the same ends. $\square$

**Lemma 2 (pairs with centre off the walk).** Let $(s,t;w)$ be a pair with $w\notin\omega$.
If $\omega$ is canonical, its two edges are not both open.
*Proof.* Suppose both are open. If $t-s=4$, the walk $v_0..v_s,w,v_t..v_n$ is open and
two steps shorter. If $t-s=2$: $v_s$ and $v_{s+2}$ have the two common neighbours $v_{s+1}$
and $w$, so $d_{s+1}\perp d_{s+2}$ and $w=v_s+d_{s+2}$. The walk $\omega'$ obtained by
replacing $v_{s+1}$ by $w$ is open, has the same ends and the same length, and its direction
sequence agrees with that of $\omega$ before position $s+1$, where it has $d_{s+2}$ instead of
$d_{s+1}$. Since the axis of $d_{s+2}$ is smaller, $d_{s+2}<d_{s+1}$ as numbers, so $\omega'$
is lexicographically smaller. ($\omega'$ is self-avoiding because $w\notin\omega$.) Either way
$\omega$ is not canonical. $\square$

## 3. Which conditions are charged

Fix the memory $L=10$, put $M=L+1$ and $K=4$. For a time $t>L$ the **window** of $t$ is
$v_{t-M},\dots,v_{t-1}$ ($L+1$ vertices); the arriving vertex is $v_t$. Everything below is
decided from the window of $t$ and the step $d_t$. For times $t\le L$ nothing is charged.

* **Rule A (chords).** At time $t>L$ every chord $\{v_a,v_t\}$ with $t-M\le a\le t-3$ is
  *charged*. Let $c_t$ be their number.
* **Rule B (pairs).** At time $t>L$, for every neighbour $w$ of $v_t$ that is not a window
  vertex (and is not $v_t$), let $s$ be the largest star time of $w$ in the window. The pair
  $(s,t;w)$ is *charged* if it is a pair (type shortcut or corner swap), $s-K\ge t-M$, and $w$
  has no star time in $[s-K,s-1]$. Let $m_t$ be the number of pairs charged at time $t$.
* **Rule C (refunds).** At time $t>L$ let $i_1<\dots<i_k$ be all star times of $v_t$ inside
  the window (this includes $t-1$). For every consecutive $(i_j,i_{j+1})$ such that
  $(i_j,i_{j+1};v_t)$ is a pair (by type), a *refund* is given unless $v_t$ has a star time in
  $[\max(i_j-K,\,t-M),\,i_j-1]$. Let $r_t$ be the number of refunds.

The **weight** of $\omega$ is

    W(omega) = p^n * prod_{t>L} q^{c_t} (1-p^2)^{m_t - r_t},        q = 1-p.

Note that rule B may charge a pair whose centre $w$ is in fact a vertex of the walk that is
visited outside the window; rule C and Lemma 4 deal with this.

**Lemma 3 (each edge is used once).** For a fixed centre $w$, every time belongs to at most
one charged pair. Consequently charged pairs with centres off the walk have pairwise
disjoint edge sets, and a chord $\{v_a,v_b\}$ is an edge of at most two charged pairs.
*Proof.* Let $(s,t;w)$ be charged at time $t$. Since $t-s\le4\le M$ and the window contains all
times in $[t-M,t-1]$, $s$ is the largest star time of $w$ below $t$, and, as
$s-K\ge t-M$, $w$ truly has no star time in $[s-K,s-1]$. If $x$ were the second time of
one charged pair $(s,x;w)$ and the first of another $(x,t;w)$, then $s\in[x-4,x-1]\subseteq[x-K,x-1]$,
a contradiction. Two charged pairs with the same second time have the same first time (the
largest star time below it). Two charged pairs $(x,t;w)$, $(x,t';w)$ with $t<t'$ are impossible
since $t$ is a star time between $x$ and $t'$. For the consequences: an edge $\{v_a,w\}$ with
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

Now consider a charged pair $(s,t;w)$ with $w=v_j$ on the walk. Rule B requires $v_j$ not in the
window of $t$ and $v_j\ne v_t$, so $j<t-M$ or $j>t$.

* $j<t-M$: the edge $\{v_j,v_t\}$ is a chord with separation larger than $M$; it is never charged
  by rule A.
* $j=t+1$: the edge $\{v_t,v_j\}$ is an edge of $\omega$ and $\{v_s,v_j\}$ is a chord charged at
  time $j$. At time $j$, $s$ and $t=j-1$ are consecutive star times of $v_j$ in the window, the
  type test is the same as at time $t$, and $v_j$ has no star time in $[s-K,s-1]$ (rule B
  held at time $t$). So rule C gives a refund for this pair.
* $j\ge t+2$: both edges are chords. If $j-s>M$, the chord $\{v_s,v_j\}$ is never charged.
  If $j-s\le M$, then $s,t$ are consecutive star times of $v_j$ in the window of $j$ and, as
  before, rule C gives a refund for this pair.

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

* `generate` enumerates the 1,117,773 sign-canonical states and, for each allowed direction,
  the exponents $(c,e)$ (integers, $0\le c\le5$, $-2\le e\le2$).
* `candidate` does 400 floating-point power iterations to guess $x$. **Not trusted.**
* `verify` takes $X_s=\lfloor10^9x_s\rfloor+1$ (64-bit integers, between 1 and $2\cdot10^9$,
  checked) and verifies $\sum_tT_{st}X_t<X_s$ for all $s$ exactly: with $p=P/Q$,
  $p\,q^c(1-p^2)^e=W_{c,e}/\mathrm{DEN}$ for the integers given in the docstring of `verify`.
  For each class $(c,e)$ the sums $\sum X_t$ over the transitions of that class out of $s$ are
  accumulated in int64 (at most 6 terms below $2\cdot10^9$, no overflow) and then combined
  with the $W_{c,e}$ as Python integers. The comparison `lhs >= rhs` is on Python integers.
  It also checks that every transition was counted.
* `main` checks $q\le(1-p^2)^2$ exactly (hypothesis of Lemma 4).

There is no rounding in the proof. Any failure raises an exception and no interval is printed.
Result of the run: $\max_s(Tx)_s/x_s<0.999821574$.

Vertices $(x,y,z)$ are coded as the integer $x+64y+4096z$; all vertices handled lie within
distance 13 of the first window vertex, so the coding is injective and adjacency is
addition of $\pm1,\pm64,\pm4096$.

## 6. Time and memory

One core, Python 3.12.

| where | wall time | peak memory |
|---|---|---|
| native (arm64 macOS, CPython 3.12, NumPy) | 29 s | 1.15 GB resident |
| project Docker sandbox (`tools/oma.sh check`) | 32 s | not measured separately (same program; limit 2 GB) |

About 17 s is the enumeration, 8 s the 400 power iterations, 4 s the exact check.

## 7. Tests made (not part of the proof)

* **Weight inequality, exact.** For a self-avoiding walk $\omega$ one can compute exactly, by a
  separate program that uses coordinates and no windows, the probability $T(\omega)$ (given
  $\omega$ open) that all chords are closed and that at every vertex $w$ off the walk no two open
  star edges form a pair (any shortcut with $t-s\ge4$, or a corner swap). This is at most the
  right side of (2), so Lemma 4 predicts $W(\omega)\ge p^nT(\omega)$. This was checked with
  `fractions.Fraction`, with $W$ computed by `transition_exponents` on sliding windows:
  all 64,661 / 308,981 / 308,981 / 1,468,313 walks of 8 / 9 / 9 / 10 steps (first step fixed)
  with memory 4 / 5 / 6 / 7 at $p=p_0$; 36,000 random walks of 14 to 30 steps with memory
  5, 7, 8, 10 at $p=p_0,\ 1/2,\ 1/10$; and 25,400 long compact random walks (30 to 60 steps,
  memory 5 to 10, at $p=p_0$ and $p=1/2$), which revisit old neighbourhoods often.
  In the long compact walks every case of the proof of Lemma 4 occurs many times: among the
  pairs charged by rule B in half of that sample, 46,713 had their centre off the walk,
  16,642 a centre visited before the window, 63,665 a centre visited at the next step,
  15,905 a centre visited later within reach of rule C, and 7,678 a centre visited later
  beyond it. At $p=1/2$ the hypothesis $q\le(1-p^2)^2$ has little room, so that run tests the
  counting argument at the end of Lemma 4.
  This test found a real error in a first version of rule C (the head $t-1$ was not counted
  among the star times, so the case $j=t+1$ of Lemma 4 was not refunded); it produced a
  violation within seconds. After the correction there are none.
* **Matrix assembly and symmetry.** A second implementation of rules A, B, C, written from
  section 3 with coordinate triples and plain list scans, was compared with the output of
  `generate` for **every** state without symmetry reduction (all sign versions) for memory
  5, 7 and 8: the multiset of (target class, $c$, $e$) of every state equals the row of its
  class (16,926 / 387,966 / 1,853,886 transitions). This checks `transition_exponents`, the
  sign symmetry and the indexing.
* **Exact check.** For memory 6, `verify` was compared with a direct `Fraction` evaluation
  of $Tx<x$ on 41 witnesses (accept/reject and the worst ratio agree).
* **Falsification.** Under `python -O`: with $P=2227$ instead of $2226$ the program raises
  in `verify` and prints no interval (the matrix has spectral radius above 1 there, about
  $1.0002$); multiplying one entry of the guessed vector by $1.01$ also makes it raise.

## 8. Caveats

* The bound is far from the numerical value $0.24881$; it is a bound, not an estimate.
* The proof in sections 1-4 is a human argument, not machine-checked; the computer part only
  certifies $Tx<x$ for the matrix that `transition_exponents` defines. A reviewer should check
  that this function implements rules A, B, C, and Lemmas 3 and 4.
* The margin is small ($\vartheta$ is close to 1) because $p_0$ was chosen close to the limit of
  this matrix. This does not affect rigour: the check is exact.
* Other open pull requests on this problem (claim values only): lower end $2209/10000$. The
  problem page also mentions an unreviewed claim $0.22251$ in a GitHub repository; neither was
  consulted beyond these numbers.
* The upper end is a citation, not a computation.

produced with Claude Code (model claude-opus-5-5)
