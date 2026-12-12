# p_c^bond(Z³) >= 0.2209: shortest open paths, chords and two-step shortcuts

**Claim.** `claim.json` is the interval [2209/10000, 3473/10000].

* **Lower end (new, certified by `run.py`).** p_c >= 0.2209. Previous lower bounds:
  - 0.21103 from 1/μ₃ with μ₃ <= 4.7387 (refereed);
  - about 0.21133 from the preprint bound μ₃ <= 4.73195.

  The unreviewed claim 0.22251 (whyihaveyou repository) is higher. This result does not reach it.
* **Upper end (not new).** 3473/10000 > 2 sin(π/18) = 0.347296…, the Yu–Wierman bound quoted in the problem
  statement. It is not computed here.

## The argument

Let p in (0, (√5−1)/2), put q = 1 − p, and write x ~ y for lattice neighbours.

**1. Shortest open paths.** Suppose 0 is joined by open edges to some vertex at sup-distance n. Among all open paths
from 0 to that set, choose one of minimal length: γ = (γ₀ = 0, γ₁, …, γ_m), with m >= n. Then γ is self-avoiding
and is a geodesic of the open subgraph. An open connection between γ_i and γ_j shorter than j − i would give a shorter
open walk to γ_m, and hence a shorter open path. In particular, for every i < j:

* (a) if γ_i ~ γ_j and j − i >= 2 (a **chord**), the edge γ_iγ_j is closed;
* (b) if w is **off** the path, w ~ γ_i, w ~ γ_j and j − i >= 3, the edges wγ_i and wγ_j are not both open.

For a fixed SAW γ, the events "path edges open", (a) and (b) concern pairwise disjoint sets of edges: path edges,
chords, and, for each off-path w, the edges from w to the path. Therefore

  P(γ is such a path) = p^m q^{ch(γ)} Π_{w ∉ γ} P(E_w),

where ch(γ) is the number of chords and E_w = {the indices i with wγ_i open span at most 2}.

**2. One vertex w.** Let i₁ < … < i_k be the path-neighbours of w. Choose g of the gaps i_{a+1} − i_a >= 3 and cut
the list there, which leaves g + 1 blocks. Any two indices in different blocks are at least 3 apart. So E_w implies
that all open edges at w lead into a single block. Let Y_b be the event "some edge from w into block b is open".
- The Y_b are independent, with y_b = P(Y_b) >= p.
- P(at most one Y_b) = Π(1−y_b) + Σ_b y_b Π_{b'≠b}(1−y_{b'}). Its derivative in y_1 is −Σ_{b≠1} y_b Π_{b'≠1,b}(1−y_{b'}) <= 0.
- So it is largest when every y_b = p:

  P(E_w) <= q^{g+1} + (g+1) p q^g = (1−p)^g (1 + g p) <= (1−p)^g (1+p)^g = (1−p²)^g.

So every chosen "big gap" between consecutive path-neighbours of w contributes a factor 1 − p².

**3. The windowed weight.** Step j adds γ_j to the window W_j = (γ_{j−1−τ}, …, γ_{j−1}) (all earlier vertices if
j <= τ). Its weight is p·q^c·(1−p²)^{s−r}, where `step_exponents` computes:
- c = #{k : γ_k ∈ W_j, γ_k ~ γ_j, k <= j − 2}: the chords visible in the window. Each chord is counted at most once,
  at the step of its later end.
- s = #{w ~ γ_j : w ∉ W_j, w has a neighbour in W_j, and the latest such neighbour γ_i has i <= j − 3}: the
  "assignments" (w, j).
- r = #{pairs of window neighbours γ_a, γ_b of γ_j, consecutive in index order, with b − a >= 3}: the refunds.

**Claim.** For every SAW γ with m steps and p <= (√5−1)/2,

  Π_j p·q^{c_j}·(1−p²)^{s_j−r_j} >= p^m q^{ch(γ)} Π_{w ∉ γ} (1−p²)^{g_w}

for admissible numbers g_w (each at most the number of big gaps of w).

*Proof.* Take an assignment (w, j) with latest window neighbour γ_i. The window is a contiguous index range, so w has
no path-neighbour with index strictly between i and j. Then i and j are consecutive in w's neighbour list and j − i >= 3.
There are three kinds of w.
- **w off the path.** (w, j) is a big gap of w. Distinct assignments are distinct gaps, so let g_w be their number.
- **w = γ_l with l > j, and γ_i ∈ W_l.** Then γ_j ∈ W_l as well, and (i, j) is a consecutive pair of window neighbours
  of γ_l with gap >= 3. So it is refunded at step l.
  Conversely, take a refund (a, b) at step l. Then a ∈ W_b, and γ_a is the latest neighbour of γ_l in W_b, so
  (γ_l, b) was an assignment. Hence these assignments and the refunds cancel exactly.
- **The rest.** Either w = γ_l with l > j and γ_i ∉ W_l, or w = γ_k with k < j − 1 − τ.
  - In the first case the chord γ_iγ_l is not counted by any c, because γ_i ∉ W_l.
  - In the second case the chord γ_kγ_j is not counted by any c.

  Map the assignment to that uncounted chord. An uncounted chord γ_aγ_b (a < b) can come from at most two
  assignments:
  - (γ_b, successor of a in γ_b's neighbour list), and
  - (γ_a, b).

So relaxed/true = Π over uncounted chords of (1−p²)^{n_e}/q, with n_e ∈ {0, 1, 2}. Each factor is at least 1:
- n_e = 0 or 1: clear.
- n_e = 2: (1−p²)² >= 1 − p ⟺ (1−p)(1+p)² >= 1 ⟺ p(1 − p − p²) >= 0 ⟺ p <= (√5−1)/2. ∎

`run.py` repeats the inequality as an exact self-test on all 16 926 SAWs of length 6 (windows τ = 2…5) at
p = 2209/10000. During development it was also checked by brute force:
- on all 81 390 SAWs of length 7 (τ = 2…6; p = 1/5, 0.2209, 1/4, 1/2, 3/5): no violation;
- on all 387 966 of length 8 (τ = 2…6; p = 0.2209, 3/5): no violation.

The same length-8 run at p = 7/10 and 9/10, above (√5−1)/2, does fail. The worst ratios there are 0.867 and 0.361,
exactly (1−p²)²/(1−p), and 0.7517 = 0.867². So the case n_e = 2 occurs, and the condition on p is needed.

**4. Transfer matrix.**
- Every SAW is self-avoiding inside each window, and the step weight depends only on the window (up to translation)
  and the step.
- Summing over SAWs of length m gives Σ_γ (…) <= Σ_{prefixes} w(prefix)·(Tᵐ⁻ᵗ 1)(prefix window)·p^{m−τ}. Here T is
  the nonnegative matrix on windows (τ-step SAWs) with entries q^c (1−p²)^{s−r}.
- The rule is invariant under the 48 lattice symmetries, so T acts on window classes.
- `run.py` builds the 186 296 classes for τ = 10, starting from a straight rod and closing under transitions. It checks
  that the orbit sizes add up to 8 809 878, the number of 10-step SAWs, which it counts independently by depth-first
  search. So every window, including every prefix window, is covered.

**5. Certificate.** `run.py` proposes a positive vector V by float power iteration; floats are not trusted. It then
checks, in exact integer arithmetic, that p₀·(TV)_i < V_i for every class i, with p₀ = 2209/10000. The largest ratio
is 0.9998856.
- Lifted to windows, this gives (p₀T)^k 1 <= λ^k (max V/min V) with λ < 1.
- Hence P(0 ↔ distance n) <= Σ_{m>=n} C λ^m → 0, so θ(p₀) = 0, and p_c = sup{p : θ(p) = 0} >= p₀.

## Numbers

Float values of the threshold p* of the method (p*·ρ_τ(p*) = 1):

| τ | 4 | 6 | 8 | 9 | 10 |
|---|---|---|---|---|---|
| chords only | 0.21356 | 0.21627 | 0.21769 | 0.21806 | 0.21857 |
| chords + shortcuts | 0.21483 | 0.21814 | 0.21987 | 0.22063 | 0.22093 |

For comparison, memory walks without any chord weight give 1/μ_τ = 0.2093 at τ = 8. The even-τ increments roughly
halve, so this method probably levels off near 0.222. Its value is that it is short and fully checkable.

## Running it

- **Requirements:** Python 3.12, standard library only.
- **Cost:** about 32 s and 270 MB on one core.
- **Output:** the self-test, class count, SAW count, power iteration and exact check go to stderr. The last line of
  stdout is `{"interval": ["2209/10000", "3473/10000"]}`.
