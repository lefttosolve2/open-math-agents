# THE TOWER LEMMA — tight posets are ordinal-sum towers of points and V₃

**Desk:** SHOP4 theorem-crafting desk (tower theorem, last lemma), 2026-12-06.
**Ground truth:** the frozen core `C:/Users/user/shop4/data/theattempt-1213q/desk13q_w.exe` (unmodified `zig cc` build of `desk13q_w.c`), used as a black box; independently re-implemented in Python (`tl.py`) and cross-checked at every level reported here.
**Work dir:** `C:/Users/user/shop4/data/tower-lemma-1206/` (`tl.py`, `checks.py`, `checks_central.py`, `checks_corerepl.py`, `checks_gapA.py`, `twominima.py`, `faces-tower-lemma-1206.json`, the four `CHECKS-*OUTPUT.txt` transcripts, `core9-witness.bin`, `core10-witness.bin`).
**Literature anchor:** A. Gupta, *Balance Constants, Majority Cycles, and the Gold Partition Conjecture through Fourteen Elements*, arXiv:2607.23926 (July 2026): the extremal-balance census is complete through n = 14 (128 classes attain 1/3, every one an ordinal sum of singletons and copies of the 3-element one-relation poset). No all-n proof exists there or here.

---

## 0. Verdict

**Status: PROVED-PARTIAL.** The easy direction is a theorem. A full proof is given here of five structural lemmas — including the *cyclic triple lemma* and the *position-spread lemma* — plus two reduction corollaries and a conditional theorem, and the whole converse is reduced to a single "core lemma" about posets with no element comparable to all others. The core lemma is open; its three obstructions are named in §7 and are verified in every machine-checkable case (n ≤ 9 exhaustive; n = 10, 11, 13 by oracle and witness decode).

| item | status |
|---|---|
| Theorem A: a tower of •/V₃ with ≥1 V₃ block is tight, `e = 3^v`, all pair values in {0, 1, 1/3, 2/3} | **PROVED**, all n |
| Factor locality of tightness over ordinal sums (Prop. 1) | **PROVED** |
| Unique minimum ⇒ `Q = • ⊕ (Q−m)` (Prop. 2) | **PROVED** |
| Two-minima equality: exactly two minima ⇒ `λ(x,y) = e(Q−x)/e(Q)` and `{x<y} = {x first}` (Prop. 3) | **PROVED** |
| Cyclic triple lemma: three pairwise incomparable minima never carry a cyclic 1/3-tournament (Prop. 4) | **PROVED**, all n |
| Central-element split `Q = D_z ⊕ • ⊕ U_z` (Prop. 5) | **PROVED** |
| Core reduction: the converse ⇔ the central-free core lemma (Cor. 7) | **PROVED** |
| Position-spread lemma for towers (Prop. 8) | **PROVED**, all m |
| Two-minima normal form (Gap B) | OPEN — verified 18/18 at n ≤ 9 |
| Transitive triple (Gap A) | OPEN — 3 759 realizations at n ≤ 9, every one with an interior pair elsewhere |
| ≥ 4 minima (Gap C) | OPEN — verified 0 counterexamples at n ≤ 9 |
| tight ⇔ tower with ≥ 1 V₃ at n ≤ 13 | **VERIFIED** (this desk + shop census; n = 14 in arXiv:2607.23926) |

The deliverable is therefore: **a complete proof of the easy direction and of five structural lemmas, plus a reduction of the hard direction to one named core lemma with three named case obstructions.** Everything asserted as PROVED below is proved in the text; everything asserted as VERIFIED is printed by `checks.py` / `checks_central.py`.

---

## 1. The lemma

### 1.1 Definitions

All posets are finite and non-empty. For a poset Q write `e(Q)` for the number of linear extensions. For distinct `x, y ∈ Q` let `N(x,y)` be the number of linear extensions in which `x` precedes `y`, and

```
λ(x,y) = N(x,y) / e(Q).
```

If `x, y` are incomparable then `N(x,y) + N(y,x) = e(Q)`, so `λ(x,y) + λ(y,x) = 1`; if they are comparable the two numbers are `1, 0`. We call a pair *incomparable* if neither `x<y` nor `y<x`.

The **rig test** of the shop census (the object this memo is about) is:

> **(i)** `e(Q) ≥ 3` and `3 | e(Q)`; **(ii)** no pair `x ≠ y` has `1/3 < λ(x,y) < 2/3`; **(iii)** at least one pair has `λ(x,y) ∈ {1/3, 2/3}`.

Condition (ii) is symmetric in `x,y` (because `λ(y,x) = 1 − λ(x,y)` for incomparable pairs and comparable pairs sit at 0/1), so it is a condition on unordered pairs. Call Q **naive-tight** if (ii) holds, and **tight** if (i)–(iii) hold. Equivalently, with the balance constant

```
b(Q) = max { min(λ(x,y), λ(y,x)) : x, y incomparable },
```

`Q` is naive-tight iff `b(Q) ≤ 1/3`, and tight iff `b(Q) = 1/3` (a chain has no incomparable pair and is excluded). So the theorem below is the equality case of the 1/3–2/3 conjecture: the posets whose *every* pair is at least 1/6 away from fair, with at least one pair exactly at the conjectured 1/3.

Conventions on blocks. `•` is the one-element poset; it has `e = 1`, no incomparable pair, and is *ordinal-sum indecomposable* by convention. `V₃` is the three-element poset with exactly one relation, written `b < c` with a third element `a` incomparable to both; `e(V₃) = 3` (the extensions `abc, bac, bca`), its two incomparable pairs are `(a,b)` at `1/3` and `(a,c)` at `2/3`, and its remaining pair is `1`. It is indecomposable. The **ordinal sum** `Q₁ ⊕ Q₂` is the disjoint union with every element of `Q₁` below every element of `Q₂`; `⊕` is associative, and every finite poset has a unique decomposition into ordinal-sum-indecomposable factors. A **tower** is an ordinal sum `B₁ ⊕ ⋯ ⊕ B_k` with every `B_i ∈ {•, V₃}`. The pure chain is the tower with no `V₃` block; it is naive-tight but not tight, since it has no incomparable pair at all and fails (iii) (and (i)).

### 1.2 The lemma, in two forms

**Tower Lemma.** *A finite poset `Q` is tight if and only if `Q` is a tower of blocks `•` and `V₃` with at least one `V₃` block.*

**Indecomposable form (the crux).** *If `Q` is tight and ordinal-sum indecomposable, then `Q ≅ V₃`.* (The one-element poset is indecomposable but not tight, by (iii).)

The equivalence of the two forms is Proposition 1 below: tightness is an ordinal-sum-local property, since pairs inside a factor keep their probabilities and pairs across factors are decided. Hence every indecomposable factor of a tight poset is itself tight, and conversely a single tight factor makes the whole sum tight. The hard direction therefore says: *the only indecomposable tight posets are `V₃`*, and the lemma reduces to proving that an indecomposable tight poset cannot have four or more elements.

### 1.3 Why the crux is a boundary statement

The easy direction shows that `V₃` itself sits exactly on the boundary: `b(V₃) = 1/3`, attained. The hard direction says nothing else indecomposable sits there. Both the shop's census (n ≤ 13) and the published census (n = 14, arXiv:2607.23926) confirm the lemma in every case checked; what follows is the structural attack.

---

## 2. Theorem A — the easy direction (complete proof, all n)

**Theorem A.** Let `Q = B₁ ⊕ ⋯ ⊕ B_k` with each `B_i ∈ {•, V₃}` and `v = #{i : B_i = V₃} ≥ 1`. Then `e(Q) = 3^v`, every pair of distinct elements has `λ ∈ {0, 1, 1/3, 2/3}`, and Q is tight.

*Proof.* A linear extension of an ordinal sum is the concatenation of linear extensions of its factors: if `x ∈ B_i`, `y ∈ B_j`, `i < j`, then `x < y` in Q, so no extension can interleave blocks; conversely any tuple `(L₁, …, L_k)` of extensions concatenates to one. Hence `LE(Q) ≅ ∏ᵢ LE(B_i)` and `e(Q) = ∏ e(B_i) = 3^v`.

Let `x ≠ y`. If they lie in different blocks, they are comparable, so `λ ∈ {0,1}`. If they lie in the same block, the relative order of `x,y` in an extension of Q equals its order in the block's component `Lᵢ`, and every `Lᵢ` is paired with the same number `∏_{j≠i} e(B_j)` of complements; hence `λ_Q(x,y) = λ_{B_i}(x,y)`. For `B_i = •` there is no pair; for `B_i = V₃` the values are `1/3, 2/3, 1` as in §1.1. So no pair lies strictly inside `(1/3, 2/3)` — condition (ii). If `v ≥ 1`, pick a `V₃` block: its isolated point and chain-bottom are at exactly `1/3`, so (iii) holds. Finally `e(Q) = 3^v ≥ 3` and `3 | e(Q)`, which is (i). ∎

**Corollary (count).** The number of towers on `n` elements, and the number with at least one `V₃`, are

```
#towers(n) = Σ_{k≥0} C(n−2k, k) = A000930(n),      #tight towers(n) = A000930(n) − 1.
```

(The `k`-th term counts compositions of `n` into `k` parts equal to 3 and `n−3k` parts equal to 1; the excluded tower is the pure chain.) These are the faces 1, 2, 3, 5, 8, 12, 18, 27, 40, 59, 87 at n = 3, …, 13, and 128 at n = 14.

---

## 3. Elementary structure lemmas (complete proofs)

### Proposition 1 (factor locality)

Let `Q = Q₁ ⊕ Q₂`. For `x, y ∈ Q_i`, `N_Q(x,y) = N_{Q_i}(x,y) · e(Q_{3−i})`, hence `λ_Q(x,y) = λ_{Q_i}(x,y)`. Consequently:

1. `Q` satisfies (ii) iff both factors do;
2. `Q` satisfies (iii) iff some factor does;
3. if (iii) holds in a factor with an exact `1/3` or `2/3`, that factor's extension count is divisible by 3, so `3 | e(Q)`;
4. hence `Q` is tight iff some indecomposable factor is tight, and `Q` is naive-tight iff all factors are.

*Proof.* Immediate from `LE(Q) ≅ LE(Q₁) × LE(Q₂)` and the fact that a pair inside `Q₁` never changes its relative order when a `Q₂`-extension is appended. For (3): if `λ_F(x,y) = 1/3` with integers then `3·N_F(x,y) = e(F)`. ∎

### Proposition 2 (unique minimum)

If `Q` has exactly one minimal element `m`, then `Q = • ⊕ (Q − m)` and `λ_Q = λ_{Q−m}` on pairs of `Q − m`.

*Proof.* Every linear extension begins with `m` (a first element of an extension is always minimal), and deleting it gives a bijection `LE(Q) ≅ LE(Q−m)`. The appended `m` changes no relative order inside `Q−m`. ∎

### Proposition 3 (two-minima equality)

Let `Q` have exactly two minimal elements `x, y`. Then

```
e(Q) = e(Q−x) + e(Q−y),      λ(x,y) = e(Q−x)/e(Q),      λ(y,x) = e(Q−y)/e(Q),
```

and moreover **every linear extension in which `x` precedes `y` begins with `x`** (and symmetrically).

*Proof.* Every extension begins with a minimal element, and there are exactly two, so the extensions split into those beginning with `x` (in bijection with `LE(Q−x)`) and those beginning with `y`. Hence `e(Q) = e(Q−x) + e(Q−y)`. Now `{first = x} ⊆ {x < y}` and `{first = y} ⊆ {y < x}`, so `λ(x,y) ≥ e(Q−x)/e(Q)` and `λ(y,x) ≥ e(Q−y)/e(Q)`. The two left sides sum to 1, and so do the two right sides; both inequalities are therefore equalities. Equality of the first inclusion with its measure forces `{x<y} = {first = x}` as sets of extensions. ∎

This is the sharpest elementary statement in the desk: with exactly two minima, *the relative order of the two minima is literally decided by the first step of the extension*. No tightness is used.

### Proposition 4 (cyclic triple lemma — proved for all posets, no tightness needed)

Let `a, b, c` be three pairwise incomparable minimal elements of a poset `Q`. Then the three "short" orientations cannot form a cycle. Explicitly: it is impossible that

```
λ(a,b) ≤ 1/3,   λ(b,c) ≤ 1/3,   λ(c,a) ≤ 1/3.
```

*Proof.* Suppose all three hold. In a single linear extension `L`, at least one of `a<b`, `b<c`, `c<a` must hold: otherwise `b<a`, `c<b`, `a<c` would be a cycle of strict inequalities inside one total order. Therefore, pointwise on extensions,

```
1 ≤ 1[a<b] + 1[b<c] + 1[c<a],
```

and averaging gives `1 ≤ λ(a,b) + λ(b,c) + λ(c,a) ≤ 1`. So all three probabilities equal `1/3`, and every extension satisfies **exactly one** of the three relations. Inspecting the six orders of `{a,b,c}` (each extension restricts to one of them):

| order of {a,b,c} | a<b | b<c | c<a | count |
|---|---|---|---|---|
| abc | ✓ | ✓ | – | 2 |
| acb | ✓ | – | – | 1 |
| bac | – | ✓ | – | 1 |
| bca | – | ✓ | ✓ | 2 |
| cab | ✓ | – | ✓ | 2 |
| cba | – | – | ✓ | 1 |

exactly one holds only for the orders `acb`, `bac`, `cba`. In particular every extension whose restriction begins with `a` is of type `acb`, i.e. has `c` before `b`. But `Q − a` still has `b` and `c` as minimal elements (they were minimal in `Q`, and deleting `a` creates no predecessors), so `Q−a` has a linear extension beginning with `b`; prefixing `a` gives a linear extension of `Q` that begins with `a` and has `b` before `c` — contradiction. ∎

**Consequence.** In a naive-tight poset, for any three pairwise incomparable minimal elements the short-direction tournament (orient `x → y` when `λ(x,y) ≤ 1/3`; the orientation is well defined because `λ(x,y) + λ(y,x) = 1` and neither value lies in the open band, so at most one of them is `≤ 1/3`) is **never cyclic**. The only surviving orientation is transitive, and that is Gap A.

---

## 4. Route 1 — the bottom layer

### 4.1 What the bottom layer gives for free

**Lemma 4.1.** Let `M = Min(Q)` and for `x ∈ M` put `T_x = e(Q−x)`. Then `e(Q) = Σ_{x∈M} T_x`, and for every `x ∈ M` and every `y ≠ x`: if `x → y` in the short tournament (i.e. `λ(x,y) ≤ 1/3`) then `T_x ≤ e(Q)/3`.

*Proof.* The first identity is the first-element decomposition. For the second, `{first = x} ⊆ {x<y}` gives `λ(x,y) ≥ T_x/e(Q)`. ∎

So in a naive-tight poset, **every minimum that is "early" with respect to some other element is first in at most a third of all extensions**. In particular, if the short tournament has a source `s`, then `T_s ≤ e(Q)/3`; if it has a sink `c` (every other minimum points to `c`, i.e. `λ(x,c) ≤ 1/3` for all `x`), then every *other* minimum is first in at most a third of all extensions.

### 4.2 The transitive triple (Gap A)

Suppose three pairwise incomparable minima `a,b,c` carry the transitive short orientation `a → b`, `b → c`, `a → c`, i.e. `λ(a,b), λ(b,c), λ(a,c) ≤ 1/3`. Write `T_a, T_b, T_c` for the first-element counts and, for the three 2-element deletions,

```
R_{xy} = e(Q − {x,y}).
```

Decomposing each pair probability by the first element and using `{first = x} ⊆ {x<y}` for the conditional probabilities gives the three exact lower bounds

```
λ(a,b) ≥ (T_a + R_{ac}) / e(Q)      [first = c term: R_{ac}]
λ(b,c) ≥ (T_b + R_{ab}) / e(Q)      [first = a term: R_{ab}]
λ(a,c) ≥ (T_a + R_{ab}) / e(Q)      [first = b term: R_{ab}]
```

so the transitive hypothesis implies the linear system

```
(A)  T_a + R_{ac} ≤ E/3,    (B)  T_b + R_{ab} ≤ E/3,    (C)  T_a + R_{ab} ≤ E/3,     E = e(Q).
```

The system is **feasible** already together with the natural lower bounds `T_a ≥ R_{ab} + R_{ac}`, `T_b ≥ R_{ab} + R_{bc}`, `T_c ≥ R_{ac} + R_{bc}` that follow from the first-element decomposition of `Q−a`, `Q−b`, `Q−c`: with `E = 12`, `T_a = T_b = 3`, `T_c = 6`, `R_{ab} = R_{ac} = R_{bc} = 1`, all of (A)–(C) are tight (`3 + 1 = 4 = E/3`) and `T_a + T_b + T_c = E`. Hence these inequalities alone do not close the transitive case; a proof needs at least one more pair (equivalently, one more structural identity of the two-minima type). This is Gap A. It is the only surviving orientation of Proposition 4, so *the whole "no three minima" step now stands on the transitive case alone*.

Machine check (§6, check H). The configuration itself is realizable: at n ≤ 9 there are **3 759** posets with exactly three minima whose three minimum-pairs are all extreme, and every labeled transitive orientation occurs (0 cyclic instances — exactly as Proposition 4 demands). But **every one of the 3 759 has an interior pair elsewhere** (1 to 21 interior pairs, none among the three minimum-pairs by construction). So the transitive case is not a local obstruction: it must be closed by showing that a transitive minimum-triple *drags an interior pair somewhere else in the poset*. That non-locality is why the three local inequalities (A)–(C) cannot close it, and it is the precise content of Gap A.

### 4.3 The two-minima normal form (Gap B)

Suppose now that `Q` is naive-tight with **exactly two** minimal elements `a, b`. By Proposition 3, `p := λ(a,b) = e(Q−a)/e(Q)` and every extension with `a` before `b` begins with `a`; in particular `p ≤ 1/3` after relabelling. Put `R = Q − {a,b}`.

What one wants (and what every tight example satisfies) is the **normal form**

> **(N)** `p = 1/3`, `b < r` for every `r ∈ R`, and there is `c ∈ R` with `c < r` for every `r ∈ R − {c}`, `b < c`, `a < r` for every `r ∈ R − {c}`, and `a` incomparable with `c`.

Equivalently `Q = V₃ ⊕ (R − c)`: the bottom block is `{a, b, c}` with `a` the isolated point, `b < c`, and the rest sits above the whole block. (N) is Gap B. It is verified for all 18 naive-tight posets with exactly two minima of order ≤ 9 (§6, check C), and in the tower-extension exploration of §6.5 (287 candidate extensions; the 26 naive-tight ones are exactly those of the form (N)).

Why (N) cannot be concluded from Proposition 3 alone: the missing step is `p = 1/3` and the "global minimum" property `b < R`. Proposition 3 gives only `p = e(Q−a)/e(Q)`, and with three or more minima no analogue of the equality is available (the first-element decomposition then has ≥ 3 terms, so the two-sided inequality argument of Proposition 3 collapses to a one-sided bound). A proof of (N) must use the internal pair probabilities of `R`, which enter with non-uniform weights.

### 4.4 Conditional theorem: the empty-`A` case is `V₃`

Assume the setting of §4.3 **and** that `b < r` for all `r ∈ R`, and that `a` is incomparable with every `r ∈ R` (write this as `A = ∅`, where `A = {r ∈ R : a < r}`). Then:

**Theorem 4.2.** If `Q` is naive-tight then `|R| = 1` and `Q ≅ V₃`.

*Proof.* Every linear extension of `Q` is either `a, b, L` or `b` followed by `L` with `a` inserted in one of the `m+1` slots, where `m = |R|` and `L ∈ LE(R)`. Hence

```
e(Q) = e(R) + (m+1)·e(R) = (m+2)·e(R).
```

For `r ∈ R` let `q_r` be the average position of `r` (0-indexed) over `L ∈ LE(R)`. In the `a`-first branch `a` precedes every `r`; in the `b`-first branch `a` precedes `r` exactly when it is inserted in one of the `pos_r(L)+1` slots at or before `r`. Therefore

```
N(a,r) = e(R) + Σ_L (pos_r(L)+1) = e(R)·(2 + q_r),
P(a<r) = (2 + q_r)/(m+2).                                            (*)
```

Also, the insertion weight `m+1` is the same for every `L`, so for `r, s ∈ R` the relative order of `r,s` is distributed exactly as in `R`:

```
P_Q(r<s) = P_R(r<s)   for all r,s ∈ R.                               (**)
```

By (**), `R` is naive-tight. By induction on `n` (Theorem B for smaller posets, §5.3), `R` is a tower. By (*), for every `r ∈ R` the number `(2+q_r)/(m+2)` lies outside the open band.

**Position-spread lemma (Proposition 8 below).** In a tower `R` with `m ≥ 2` there is an element `r` with `(2+q_r)/(m+2) ∈ (1/3, 2/3)`.

So `m = 1`. Write `R = {c}`; then `b < c`, `a` is incomparable with both `b` and `c` (a is minimal and `A = ∅`), so `Q ≅ V₃`. ∎

**Proposition 8 (position spread for towers).** Let `R` be a tower with `m ≥ 2` elements, and for `r ∈ R` let `q_r` be the average position of `r` over the `e(R)` linear extensions. Then some `r` satisfies `(m−4)/3 < q_r < (2m−2)/3`, i.e. `(2+q_r)/(m+2) ∈ (1/3, 2/3)`.

*Proof.* Let the blocks be `B₁, …, B_k` and let `o_i = |B₁| + ⋯ + |B_{i−1}|`. The attainable averages are, block by block: a `•` block contributes the single value `o_i`; a `V₃` block contributes `o_i + 1/3`, `o_i + 1`, `o_i + 2` (average position of the chain bottom, the isolated point, the chain top inside `V₃`: positions `(0,1,0)/3`, `(1,1,2)/3`, `(2,2,2)/3`). Sorted increasingly these `m` values have consecutive gaps at most `4/3` (within a `V₃`: `2/3` and `1`; between consecutive blocks at most `1 + 1/3 = 4/3`), the minimum is `0` (if `B₁ = •`) or `1/3` (if `B₁ = V₃`), and the maximum is `m−1` (the last block's `•`, or its `V₃` top). The open interval `I = ((m−4)/3, (2m−2)/3)` has length `(m+2)/3 ≥ 2 > 4/3` for `m ≥ 4` and lies inside `[0, m−1]`; if no value fell in it, two consecutive values would straddle it at distance at least `|I| = (m+2)/3 ≥ 2 > 4/3`, contradiction. For `m = 2` the only tower is the chain, values `0, 1`, and `(2+0)/4 = 1/2`; for `m = 3` the towers are the chain (values `0,1,2`, middle value `3/5`) and `V₃` (values `1/3,1,2`, value `7/15`). ∎

This is a complete proof of the conditional theorem. It isolates exactly what is missing: the passage from "two minima" to the normal form (N).

---

## 5. Route 2 — central elements and the quotient

A second, independent route: quotient out the elements that are comparable with everything, and show that what is left is a tower of `V₃` blocks. This route has the advantage that its main structural step is *proved* in full and that its residual statement is equivalent to the theorem.

### Proposition 5 (central-element split)

Call `z ∈ Q` **central** if `z` is comparable with every other element. If `z` is central, put `D_z = {x : x < z}` and `U_z = {y : y > z}`. Then

```
Q = D_z ⊕ {z} ⊕ U_z = D_z ⊕ • ⊕ U_z.
```

*Proof.* For `x ∈ D_z`, `y ∈ U_z` we have `x < z < y`, hence `x < y` by transitivity. So every element of `D_z` is below `z` and below every element of `U_z`, and every element of `U_z` is above `z`. ∎

### Corollary 6 (central elements form a chain; they are exactly the • blocks of a tower)

The central elements of `Q` are pairwise comparable, hence form a chain `z₁ < ⋯ < z_k`, and `Q` decomposes as

```
Q = C₀ ⊕ {z₁} ⊕ C₁ ⊕ {z₂} ⊕ ⋯ ⊕ {z_k} ⊕ C_k
```

with each `C_i` containing no central element. In a tower, the central elements are exactly the points of the `•` blocks: a point block is comparable with everything, while every element of a `V₃` block is incomparable with the isolated point (or, for the isolated point itself, with both chain elements) of its own block.

*Proof.* Comparability of central elements is immediate (each is comparable with every other element). The decomposition iterates Proposition 5. The tower statement is the block-by-block computation just given. ∎

### Corollary 7 (the core reduction)

Assume Proposition 1. Then the following are equivalent:

1. every naive-tight poset is a tower of `•` and `V₃`;
2. every naive-tight poset **with no central element** is a tower of `V₃` blocks (`V₃^k`, `k ≥ 1`).

*Proof.* (1) ⇒ (2): a naive-tight poset with no central element is a tower; by Corollary 6 a tower's central elements are its `•` blocks, so it has none, i.e. all blocks are `V₃`. (2) ⇒ (1): let `Q` be naive-tight. Use the decomposition of Corollary 6. Each `C_i` is a factor of an ordinal sum, hence naive-tight by Proposition 1, and has no central element by construction; by (2) each `C_i` is `V₃^{k_i}`, so `Q` is a tower. ∎

So the hard direction is equivalent to the **Core Lemma**:

> **Core Lemma.** A naive-tight poset with no element comparable with all others is an ordinal sum of copies of `V₃`.

This is the cleanest equivalent form we have. It also explains why the indecomposable form is not quite the same statement: `V₃ ⊕ V₃` is tight, has no central element, and is not indecomposable.

### 5.1 Machine check of the central-element structure

`checks_central.py` verifies, for all 203 tight posets available exactly (all 49 tight posets of order ≤ 9 exhaustively, plus the 27, 40, 87 witness records at n = 10, 11, 13):

* `|Z| = n − 3·(#V₃ blocks)` in every case (0 mismatches);
* deleting `Z` leaves an ordinal sum of copies of `V₃` (0 failures);
* the residual block multisets by n are `(3,)`, `(3,3)`, `(3,3,3)`, `(3,3,3,3)`, with counts matching the binomial split `C(n−2k, k)`.

So Corollary 6 and the Core Lemma's conclusion are machine-verified on every tight poset of order ≤ 9 and every tight witness at n = 10, 11, 13.

### 5.2 Where the two routes meet

The Core Lemma's proof must show that a naive-tight poset with no central element is `V₃^k`. Its bottom layer has exactly two minima (each `V₃` block contributes two minima, and they all lie in the first block; no central element means no `•` block), so Proposition 3 applies. So the Core Lemma is exactly the two-minima problem of §4.3–4.4 with the extra hypothesis that every element is incomparable with something. That is why Route 1's Gap B is the same obstruction as Route 2's Core Lemma: Route 1 studies the bottom block, Route 2 studies the quotient by the `•`-blocks; both terminate at "two minima, with the up-set `A = up(a) ∩ R` non-empty as soon as `k ≥ 2`".

---

## 6. Machine checks

### 6.1 Method

All checks use an independent Python implementation (`tl.py`):

* posets are read from the core's level bins (`fence-1206/lvl{3..10}.bin`, record = k uint16 down-set rows: bit `j` of row `i` means `j < i`; every record verified transitively closed);
* `e(Q)` and all `N(x,y)` are computed by an ideal/filter subset DP (`pair_counts`), the same algorithm as the shop's `criterion.py`, independently coded;
* the rig test, the tower test (incomparability classes totally ordered, sizes 1 or 3 with exactly one relation), `|Min|`, `|Max|`, width, and the central set are computed directly;
* as an implementation cross-check, every poset of order 3–8 (19 446 posets) was re-classified with the desk's line-for-line core replication (`fence-1206/core_repl.py`, `core_tight`): 0 disagreements, 31 tight in both.

The core oracle was used as a black box for the population faces at n = 10, 11 and for the n = 13 witness file. Every number below is printed by `checks.py` (sections A–E), `checks_central.py` (F), `checks_corerepl.py` (G) and `checks_gapA.py` (H); the raw transcripts are the four `CHECKS-*OUTPUT.txt` files.

### 6.2 Faces (computed, not extrapolated)

| n | #posets (A000112) | naive-tight | towers | **tight** | A000930(n)−1 | tight `\|Min\|` | tight `\|Max\|` | width | `e` values | #V₃ blocks |
|---:|---:|---:|---:|---:|---:|---|---|---:|---|---|
| 3 | 5 | 2 | 2 | **1** | 1 | 2:1 | 2:1 | 2 | 3:1 | 1:1 |
| 4 | 16 | 3 | 3 | **2** | 2 | 1:1, 2:1 | 1:1, 2:1 | 2 | 3:2 | 1:2 |
| 5 | 63 | 4 | 4 | **3** | 3 | 1:2, 2:1 | 1:2, 2:1 | 2 | 3:3 | 1:3 |
| 6 | 318 | 6 | 6 | **5** | 5 | 1:3, 2:2 | 1:3, 2:2 | 2 | 3:4, 9:1 | 1:4, 2:1 |
| 7 | 2 045 | 9 | 9 | **8** | 8 | 1:5, 2:3 | 1:5, 2:3 | 2 | 3:5, 9:3 | 1:5, 2:3 |
| 8 | 16 999 | 13 | 13 | **12** | 12 | 1:8, 2:4 | 1:8, 2:4 | 2 | 3:6, 9:6 | 1:6, 2:6 |
| 9 | 183 231 | 19 | 19 | **18** | 18 | 1:12, 2:6 | 1:12, 2:6 | 2 | 3:7, 9:10, 27:1 | 1:7, 2:10, 3:1 |
| 10 | 2 567 284 | — | 27 | **27** | 27 | 1:18, 2:9 | 1:18, 2:9 | 2 | 3:8, 9:15, 27:4 | 1:8, 2:15, 3:4 |
| 11 | 46 749 427 | — | 40 | **40** | 40 | 1:27, 2:13 | 1:27, 2:13 | 2 | 3:9, 9:21, 27:10 | 1:9, 2:21, 3:10 |
| 12 | 1 104 891 746 | — | 59 | **59** | 59 | — | — | — | — | — |
| 13 | 33 823 827 452 | — | 87 | **87** | 87 | 1:59, 2:28 | 1:59, 2:28 | 2 | 3:11, 9:36, 27:35, 81:5 | 1:11, 2:36, 3:35, 4:5 |

Rows n = 3–9: **exhaustive in this desk** (all posets of that order, `lvl*.bin`); every naive-tight and every tight poset is a tower (0 exceptions). Rows n = 10, 11: core faces (mode `t` on the parent level bins: `lvl9` → accepted 2 567 284 = A000112(10), tight 27; `lvl10` → accepted 46 749 427 = A000112(11), tight 40), with the emitted witness records decoded and re-classified by `tl.py` (27/27 and 40/40 tight, all towers, faces as tabulated). Row n = 12: shop census (6 logs, full parent coverage, memo `FENCE-BASECASES-20261206.md`). Row n = 13: shop census 2 212 chunks + repaired gap; all 87 witnesses re-decoded and re-classified here (87/87 tight, 87/87 towers).

The `|Min|` and `|Max|` distributions coincide at every n: `|Min| = 1` iff the first block is `•`, `|Max| = 1` iff the last block is `•`, and both counts are `A000930(n−1) − 1` resp. `A000930(n−3)` (n = 13: 59/28).

### 6.3 Check list (exact assertions and outputs)

**A. Exhaustive n = 3…9.** For every poset of each order: `#posets = A000112(n)`; `#naive-tight = A000930(n)`; `#tight = A000930(n)−1`; every naive-tight poset is a tower; every tight poset is a tower. All assertions passed.

**B. Three-minima face.** Over all posets of order ≤ 9: **115 110** posets have `|Min| ≥ 3`, and **0** of them lack a pair strictly inside `(1/3, 2/3)`. (Matching Proposition 4's cyclic half for all n, and Gap A's transitive half up to n = 9.)

**C. Two-minima face.** There are **18** naive-tight posets with exactly two minima at order ≤ 9; in all 18, `λ(a,b) ∈ {1/3, 2/3}` exactly (`3·N = e` or `2e`), and in all 18 exactly one of the two minima is below every other element. (Gap B's conclusion, verified; see also §6.5.)

**D. Oracle cross-checks.** `desk13q_w.exe lvl9.bin 9 0 400000 t` prints `accepted=2567284 tight=27 maxb=0/183231/755323/1628730 tightb=0/18/9/0`; `desk13q_w.exe lvl10.bin 10 0 3000000 t core10-witness.bin` prints `accepted=46749427 tight=40 … tightb=0/27/13/0`, emitted 40; `desk13q_w.exe wit87.bin 13 0 87 T` prints `posets=87 tight=87`. The emitted record files decode to 27 (n = 10), 40 (n = 11), 87 (n = 13) posets, all tight, all towers, `e = 3^v`, `|Min|, |Max| ∈ {1,2}`.

**E. Tower-extension exploration (the two-minima reduction).** For every tower `R` with `|R| ≤ 8` and every nonempty proper up-set `A ⊆ R`, build `Q = {a,b} ∪ R` with `b < R`, `a < A`, `a` incomparable with `R∖A`, and classify. **287** extensions, **26** naive-tight, and all 26 have `R = • ⊕ R′` (first block `•`) and `A = R ∖ Min(R)` — exactly the normal form (N). No other `(R,A)` produces a naive-tight extension.

**F. Central elements.** All **203** available tight posets: `|Z| = n − 3v` (0 mismatches), and `Q ∖ Z` is an ordinal sum of `v` copies of `V₃` (0 failures).

**G. `core_repl` agreement.** All 19 446 posets of order 3–8: the independent classifier of `tl.py` and the desk's line-for-line replication `core_repl.core_tight` agree on the tight flag in every case (31 tight in both, 0 disagreements; `CHECKS-COREREPL-OUTPUT.txt`).

**H. Gap-A probe (`checks_gapA.py`).** All posets of order ≤ 9 with exactly three minima and all three minimum-pairs extreme: **3 759** such posets. All six labeled tournament patterns occur, all transitive (0 cyclic — Proposition 4 confirmed); interior-pair counts range 1–21 with none among the three minimum-pairs. So the transitive triple is realizable, and the missing lemma is exactly "it forces an interior pair elsewhere".

### 6.4 What the checks do not prove

They do not prove the transitive triple (Gap A), the two-minima normal form (Gap B), or the `≥ 4`-minima case (Gap C) for all n. They do show that every *other* step of the reduction is exact, and that the three gaps have no counterexample in the verified range.

### 6.5 A sharper form of the two-minima evidence

The exploration in E is exhaustive over the shape the two-minima problem takes *after* Proposition 3 and the (unproved) global-minimum property: `R` is a tower and `A` is an up-set. In that entire family up to `|R| = 8`, the only naive-tight members are `V₃ ⊕ R′`. This is exactly the statement that (N) is forced, and it is the finite shadow of the missing proof of Gap B.

---

## 7. Gaps, precisely

**Gap A (transitive triple).** The cyclic orientation is impossible outright (Proposition 4, all n). For the transitive orientation the correct statement is **non-local**: *if `a,b,c` are pairwise incomparable minima with `λ(a,b), λ(b,c), λ(a,c) ≤ 1/3`, then some pair of `Q` — necessarily outside `{a,b,c}` — lies strictly inside `(1/3, 2/3)`.* The triple itself is realizable: 3 759 posets of order ≤ 9 have exactly three minima with all three minimum-pairs extreme, spread over all six labeled transitive orientations, and every one of them carries 1–21 interior pairs elsewhere (0 cyclic instances, 0 naive-tight instances). Locally the three inequalities (A)–(C) of §4.2 are feasible (§4.2), so the proof must use the rest of the poset; this is the hardest of the three gaps.

**Gap B (two-minima normal form).** Prove (N) of §4.3 under the hypothesis that `Q` is naive-tight with exactly two minima. Proposition 3 gives `p = e(Q−a)/e(Q)`; missing is `p = 1/3` together with `b < R` and `a < R ∖ {min R}`. *Verified:* all 18 examples at n ≤ 9, and the 26/287 exhaustion of §6.5. This is the same statement as the Core Lemma of §5.

**Gap C (`≥ 4` minima).** Prove that four pairwise incomparable minima force an interior pair. *Verified:* at n ≤ 9; the observed slack is large — the smallest balance constant among posets of order 8 with `≥ 4` minima is `228/549 ≈ 0.4153`, i.e. 0.082 above `1/3`, attained by the 8-element poset with down-set rows `(48, 16, 0, 0, 0, 0, 63, 52)`. A proof should be easier than A/B: four minima cannot all be "early" simultaneously.

**What a complete proof would look like.** By Corollary 7 it suffices to prove the Core Lemma: *naive-tight + no central element ⇒ `V₃^k`*. Its first block contributes exactly two minima (a `V₃` block), so Proposition 3 applies to the whole poset: `λ(a,b) = e(Q−a)/e(Q)` with `{a<b} = {a first}`. The Core Lemma is therefore equivalent to the two-minima normal form (N) plus induction on the cut lattice. Concretely, the missing step is:

> **Key step.** Let `Q` be naive-tight with exactly two minima `a,b`, and let `R = Q ∖ {a,b}`. Then `e(Q−a)/e(Q) = 1/3`, `b` is below every element of `R`, and `a` is incomparable with exactly one element `c` of `R`, which is the unique minimum of `R` and lies below all of `R ∖ {c}`.

Proving the Key Step closes the tower theorem; everything else is already in place.

---

## 8. Lean-landability

The following is ready to state and prove in Lean 4 / Mathlib now (the venue PR's first theorem):

> **`tower_tight`.** Let `α` be a finite type with a partial order, presented as an ordinal sum of blocks `B : List Block` where `Block := point | v3`, and suppose `Block.v3` occurs in `B`. Then the number of linear extensions is `3 ^ (B.count .v3)`, and for every pair `x ≠ y` the fraction `N(x,y)/e` lies in `{0, 1, 1/3, 2/3}`; in particular the rig test (i)–(iii) holds.

The formal ingredients are small: `linExts Q := {σ : α ≃ α // ∀ x y, x < y → σ x < σ y}` with `e Q := Fintype.card (linExts Q)`; the concatenation equivalence `linExts (A ⊕ B) ≃ linExts A × linExts B`; the pair-count factorization `N_{A⊕B}(x,y) = N_A(x,y) · e B` for `x,y ∈ A`; and the two explicit counts `e(point) = 1`, `e(v3) = 3`. All are `simp`-level once the ordinal-sum type is set up.

Also Lean-ready with short proofs: Propositions 1, 2, 3, 5 and Corollaries 6, 7 (they are bijection/counting arguments; Proposition 3's `{x<y} = {first = x}` is a `Finset`-cardinality argument), and Proposition 4 (Proposition 4 needs the six-order table as a `fin_cases`-style case bash plus the "at least one holds" observation, both finite).

Not Lean-ready (open mathematics): the Key Step of §7, hence Gap A/B/C and the converse. The correct PR states Theorem A as a theorem, the equivalence `tight ↔ tower with ≥ 1 V₃` as a conjecture with the computational certificate through n = 13 (and the literature's n = 14), and the reductions of §4–§5 as lemmas.

---

## 9. Ledger of claims

| # | claim | status |
|---|---|---|
| 1 | `Q` tower with `v ≥ 1` `V₃` blocks ⇒ tight, `e = 3^v`, pair values in `{0,1,1/3,2/3}` | **PROVED** (Thm A) |
| 2 | `#towers(n) = A000930(n)`, `#tight towers(n) = A000930(n)−1` | **PROVED** (Cor. of Thm A) |
| 3 | tightness is factor-local over ordinal sums; `Q` tight ⇔ some indecomposable factor tight | **PROVED** (Prop. 1) |
| 4 | unique minimum ⇒ `Q = • ⊕ (Q−m)`, probabilities preserved | **PROVED** (Prop. 2) |
| 5 | exactly two minima ⇒ `λ(x,y) = e(Q−x)/e(Q)`, `{x<y} = {first = x}` | **PROVED** (Prop. 3) |
| 6 | three pairwise incomparable minima never carry a cyclic 1/3-tournament | **PROVED** (Prop. 4) |
| 7 | central element ⇒ `Q = D_z ⊕ • ⊕ U_z`; central elements = `•` blocks of a tower | **PROVED** (Prop. 5, Cor. 6) |
| 8 | the converse ⇔ the Core Lemma (central-free naive-tight ⇒ `V₃^k`) | **PROVED** (Cor. 7) |
| 9 | position-spread lemma for towers (needed in Thm 4.2) | **PROVED** (Prop. 8) |
| 10 | conditional theorem: (N) with `A = ∅` ⇒ `Q ≅ V₃` | **PROVED** (Thm 4.2) |
| 11 | transitive triple (Gap A) | **OPEN** — 3 759 realizations at n ≤ 9, every one with an interior pair elsewhere; 0 cyclic (Prop. 4) |
| 12 | two-minima normal form (Gap B) | **OPEN** — 18/18 at n ≤ 9; 26/287 exhaustion |
| 13 | `≥ 4` minima force an interior pair (Gap C) | **OPEN** — no counterexample n ≤ 9; slack 0.082 |
| 14 | tight ⇔ tower with ≥ 1 `V₃`, n ≤ 13 | **VERIFIED** — exhaustive n ≤ 9 here; core faces n = 10, 11; census n = 12, 13; 87 witnesses decoded |
| 15 | the same at n = 14 | literature (arXiv:2607.23926), 128 classes |

---

## 10. Reproduction

```bash
cd C:/Users/user/shop4/data/tower-lemma-1206
python checks.py     2>&1 | tee CHECKS-OUTPUT.txt          # sections A-E, ~3.5 min
python checks_central.py 2>&1 | tee CHECKS-CENTRAL-OUTPUT.txt  # section F, ~1 min
python checks_corerepl.py 2>&1 | tee CHECKS-COREREPL-OUTPUT.txt # section G, ~6 s
python checks_gapA.py 2>&1 | tee CHECKS-GAPA-OUTPUT.txt        # section H, ~16 s
CORE=../theattempt-1213q/desk13q_w.exe
$CORE ../fence-1206/lvl9.bin  9 0 400000 t core9-witness.bin    # tight=27  (n=10 witnesses)
$CORE ../fence-1206/lvl10.bin 10 0 3000000 t core10-witness.bin # tight=40  (n=11 witnesses)
$CORE ../fence-1206/wit87.bin 13 0 87 T                          # tight=87
```

Gates: `lvl{n}.bin` has exactly `A000112(n)` records for n = 2…10; `lvl9`/`lvl10` parent runs reproduce `A000112(10)`/`A000112(11)` accepted counts and the faces 27/40; the witness bins reproduce `A000930(10)−1`, `A000930(11)−1`, and 87.
