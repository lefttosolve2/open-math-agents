# GAP A AND K6 — BOTH CLOSE ON ONE WASH-OUT LEMMA

**Desk:** SHOP4 theorem-crafting desk 4 (tower lemma: Gap A + K6), 2026-12-06.
**Status: PROVED-PARTIAL, both targets.** Gap A (naive-tight with ≥ 3 minima has an interior pair) and K6 (naive-tight with exactly two minima forces `|Min(R)| = 1`) are **reduced to one lemma**, the *wash-out lemma* **(W)** of §4 — a statement about inserting a single minimum below an up-set — and both reductions are proved in full here. Everything else in both targets is either proved outright (A1–A4, K1, K2) or is already in the tower/GAPB/BI memos. (W) itself is verified exhaustively for every base of order `|P| ≤ 8` (605 059 insertions, 36 with an interior base, **36/36 towers**), reproducing the GAPB gate of 24 at `|P| ≤ 7`. The wash-out lemma is therefore the single remaining mathematical input of the whole programme (the only other residues are the Case-β statement R2 and the cross-shuffle statement R3, both older and narrower; see §7).
**Targets (verbatim).**
* **Gap A.** In a naive-tight `Q` with `|Min(Q)| ≥ 3`, some pair lies strictly inside `(1/3, 2/3)`.
* **K6.** If `Q` is naive-tight with exactly two minima `a,b` and `R = Q∖{a,b}`, then `|Min(R)| = 1`.
**Work files:** `C:/Users/user/shop4/data/tower-lemma-1206/ga_*.py`, `ga-*-OUTPUT.txt`, `ga-*.json`.
**Ground truth:** frozen core `data/theattempt-1213q/desk13q_w.exe` (black box), independent Python re-implementation `tl.py`, exhaustive level bins `data/fence-1206/lvl3..10.bin`, witness bins `core9-witness.bin`, `core10-witness.bin`, `fence-1206/wit87.bin`.
**Write-time anchor (zone law):** epoch `1796573221` = 2026-12-06T16:07:01Z (`date -u +%s`, machine door).
**Literature anchor:** A. Gupta, arXiv:2607.23926 — 128 classes attain `1/3` at `n = 14`, every one an ordinal sum of singletons and copies of `V₃` (= 2-chain + isolated point). The general `1/3–2/3` problem is open (best general constant `(5−√5)/10`, Brightwell–Felsner–Trotter 1995); no all-`n` extremal-locus proof exists in the literature.

---

## 0. Verdict

| # | item | status |
|---|---|---|
| 1 | **A1 — transitive tournament.** For any `k ≥ 3` pairwise incomparable minima the "short" orientation is a total order (Prop. 4 of the tower memo forbids every cyclic triangle; a tournament with no cyclic triangle is transitive) | **PROVED**, all `n` |
| 2 | **A2 — exact three-minima decomposition.** With `T_m = e(Q−m)`, `R_{uv} = e(Q−{u,v})`, `S = ΣR_{uv}`, `Z_m = {s ∉ Min(Q) : s minimal in Q−m}`, `X = Σ_m Σ_{s∈Z_m} e(Q−{m,s})`: `E = T_x+T_y+T_z = 2S + X`, `T_i = A_i + X_i`, and the exact pair identity `N(x<y) = T_x + N_{Q−z}(x<y)` | **PROVED**, all `n`; machine-checked on 6 576 three-minima posets (`n ≤ 8`), 0 failures |
| 3 | **A3 — the local route is dead.** If `X = 0` the three inequalities `λ(x,y), λ(y,z), λ(x,z) ≤ 1/3` are inconsistent; hence every extreme minimum-triple carries a *private* element (`X > 0`) | **PROVED**, all `n`; machine-checked 3 759/3 759 (`n ≤ 9`) have `X > 0` |
| 4 | **A4 — early/late dichotomy.** A minimum with `T_m > E/3` satisfies `λ(m,r) ≥ 2/3` for every `r` incomparable with it | **PROVED**, all `n` |
| 5 | **Reduction A (Gap A).** `(W)` + strong induction ⇒ Gap A (and with it Gap C) | **PROVED** reduction (§2.5) |
| 6 | **K1 — K6, case 1.** `A' = B' = ∅ ⇒ λ(a,b) = 1/2` (so `Q` is not naive-tight) | **PROVED**, verified 405/405 |
| 7 | **K2 — the two-tower block theorem.** If `Min(A') = {m₁}`, `Min(B') = {m₂}` and `Q−a`, `Q−b` are both towers, then `Q = ({a<m₁} ⊔ {b<m₂}) ⊕ S` and `λ(a,b) = 1/2` | **PROVED**, verified 8/8 |
| 8 | **Reduction K (K6).** `(W)` + strong induction ⇒ K6 | **PROVED** reduction (§3.4) |
| 9 | **Wash-out lemma (W)**: if `Q = P + z` (z a new minimum below an up-set `C ⊆ P`) is naive-tight and `P` has an interior pair, then `Q` is a tower | **OPEN** — verified for all `|P| ≤ 8` (36 hypotheses, 36 towers; gate 24 at `|P| ≤ 7`), 0 exceptions |
| 10 | Machine faces: extreme minimum-triples, extreme minimum-quadruples, K6 case counts, `(K6-α)` family | **COMPUTED** (§6) |

**The two-line summary.** Gap A and K6 are not two problems: **they are one**, and the shared content is the wash-out lemma (W) — the assertion that the one-minimum insertion `P ↦ P+z` can destroy *all* interior pairs of its base only when the result is a tower. Everything else in both targets is now an exact and proved computation, and every use of the induction hypothesis is a use of a tower, never of naive-tightness in the abstract.

---

## 1. Setting and what is reused

`Q` is finite, `e(Q)` its number of linear extensions, `N(x,y)` the number with `x` before `y`, `λ(x,y) = N(x,y)/e(Q)`, `E = e(Q)`. `Q` is **naive-tight** iff no pair has `λ ∈ (1/3,2/3)` (the rig's condition (ii)); **tight** adds `3 | E`, `E ≥ 3`, and a pair exactly at `1/3` or `2/3`. A **tower** is an ordinal sum of blocks `•` and `V₃` (`V₃` = one relation + isolated point). `b(Q) = max{min(λ,1−λ)}` over incomparable pairs, so naive-tight `⟺ b(Q) ≤ 1/3`.

Reused without proof (all in `TOWER-LEMMA-ATTEMPT`, `TOWER-GAPB`, `TOWER-BI`):

* **Prop. 1** (factor locality): `Q = Q₁ ⊕ Q₂` ⇒ `λ_Q = λ_{Q_i}` on pairs of `Q_i`; `Q` naive-tight ⟺ both factors are.
* **Prop. 2** (unique minimum): `m` the only minimum ⇒ `Q = • ⊕ (Q−m)` and `λ_Q = λ_{Q−m}`.
* **Prop. 3** (two minima): `e(Q) = e(Q−x) + e(Q−y)`, `λ(x,y) = e(Q−x)/e(Q)`, and `{x<y} = {first = x}` as *sets* of extensions.
* **Prop. 4** (cyclic triple): three pairwise incomparable minima never satisfy `λ(a,b), λ(b,c), λ(c,a) ≤ 1/3` simultaneously.
* **Prop. 5** (central split) and **Prop. 8** (position spread for towers: the average positions `q_r` of a tower are `[0,m−1]`-valued with consecutive gaps `≤ 4/3`, so every open interval of length `> 4/3` inside `[0,m−1]` is hit).
* **Tower Theorem** (GAPB Thm 3.1): for a tower `R` and up-sets `A,B` with `A ∪ B = R`, the poset `Q = {a,b} ∪ R` (`a<A`, `b<B`, `a⊥b`) is naive-tight **iff** `{A,B} = {R, R∖{c}}`, `c = min R`; equivalently, a tower with two minima never extends naively-tightly.
* **μ-formulas** (BI Thm 3.2): with `A' = A∖B`, `B' = B∖A` (disjoint down-sets), `C = A∩B`, `μ(D) = Σ_{J ideal, J⊆D} e(J)e(R∖J)`: `E = μ(A')+μ(B')`, `λ(a,b) = μ(A')/E`, `λ(a,r) = (μ(A')+μ(B'∖r))/E`, `λ(b,r) = (μ(B')+μ(A'∖r))/E`.
* **IH** (strong induction hypothesis, the programme's induction): every naive-tight poset of order `< n` is a tower.

---

## 2. Gap A

Throughout §2, `Min(Q) = {x,y,z}` where stated, `m ∈ Min(Q)` in the reduction, and the three minima are pairwise incomparable (distinct minimal elements never compare).

### 2.1 A1: the short tournament is transitive (all `k`)

**Theorem A1.** Let `M ⊆ Min(Q)` be any set of pairwise incomparable minima and orient `u → v` when `λ(u,v) ≤ 1/3`. This orientation is well defined (at most one of `λ(u,v), λ(v,u)` is `≤ 1/3`), and it is a **transitive tournament**: `M` carries a total order `m₁ → m₂ → … → m_k` with `λ(m_i,m_j) ≤ 1/3` for all `i < j`.

*Proof.* Well-definedness: `λ(u,v)+λ(v,u) = 1` and not both are `≤ 1/3`. Cyclic triangles are forbidden by Prop. 4. A tournament all of whose triangles are transitive is itself transitive: if some directed cycle existed, a shortest one has length `≥ 3` and its first three vertices (with a chord) produce a cyclic triangle. ∎

So in a naive-tight `Q` the minima are *totally ordered* by shortness, for every `k`. This is what lets Gap A be attacked at `k = 3` and then at general `k` with the same inequalities.

### 2.2 A2: the exact three-minima decomposition

**Theorem A2.** Let `Min(Q) = {x,y,z}`. Put `T_m = e(Q−m)`, `R_{uv} = e(Q−{u,v})`, `A_i = Σ_{j≠i} R_{m_i m_j}`, `S = Σ_{i<j} R_{m_i m_j}`, `Z_m = {s ∈ Q∖Min(Q) : s minimal in Q−m}`, `X_m = Σ_{s∈Z_m} e(Q−{m,s})`, `X = Σ_m X_m`. Then

```
(i)   E = T_x + T_y + T_z
(ii)  T_i = A_i + X_i          (so T_i ≥ A_i, with equality iff Z_{m_i} = ∅)
(iii) E = 2S + X,              X ≥ 0
(iv)  N(x<y) = T_x + N_{Q−z}(x<y)      (z the third minimum)
```

*Proof.* (i) every extension begins with a minimum. (ii) `Min(Q−m_i) = (Min(Q)∖{m_i}) ∪ Z_{m_i}` — an element of `Min(Q)∖{m_i}` stays minimal, and an element `s ∉ Min(Q)` becomes minimal exactly when all its predecessors reduce to `m_i`, which is the definition of `Z_{m_i}`; the first-element decomposition of `Q−m_i` gives `T_i = Σ_{m'∈Min(Q−m_i)} e(Q−m_i−m') = A_i + X_i`. (iii) sum (ii) over `i` and use `Σ_i A_i = 2S`. (iv) an extension of `Q` with `x<y` either begins with `x` (all `T_x` of them) or with `z`, the tail then being an extension of `Q−z` with `x<y` (`y` first is impossible); these classes are disjoint and exhaustive. ∎

**Remark A2a (measured).** `ga_identities.py` checks (i)–(iv) together with `T_i ≥ A_i` and `T_i = A_i ⟺ Z_i = ∅` on **every** poset with exactly three minima of order `≤ 8` (6 576 posets: 3, 15, 88, 642, 5 828 at `n = 4..8`): **0 failures**. Distribution of `X`: `X > 0` in 5 536, `X = 0` in 1 040; `Z_m ≠ ∅` for at least one `m` in 6 444.

### 2.3 A3: the local route is dead — and why the proof must be non-local

**Theorem A3.** With the notation of A2, if `X = 0` then the three inequalities `λ(x,y) ≤ 1/3`, `λ(y,z) ≤ 1/3`, `λ(x,z) ≤ 1/3` are inconsistent. Hence in every poset whose three minimum-pairs are all extreme in the transitive pattern, `X > 0`.

*Proof.* If `X = 0` then `Z_m = ∅` for all `m`, so `Q−m` has exactly the two minima of `Min(Q)∖{m}` and Prop. 3 applies to it. Then `T_i = A_i`, `E = 2S`, and (iv) gives, with `a = R_{xy}`, `b = R_{xz}`, `c = R_{yz}`:

```
λ(x,y) = (T_x + e(Q−z−x))/E = (a+b + b)/(2S) = (a+2b)/(2S)
λ(y,z) = (T_y + e(Q−x−y))/E = (a+c + a)/(2S) = (2a+c)/(2S)
λ(x,z) = (T_x + e(Q−y−x))/E = (a+b + a)/(2S) = (2a+b)/(2S).
```

`λ(x,y) ≤ 1/3 ⟺ a+4b ≤ 2c`; `λ(y,z) ≤ 1/3 ⟺ 4a+c ≤ 2b`; `λ(x,z) ≤ 1/3 ⟺ 4a+b ≤ 2c`. The middle inequality gives `2b ≥ 4a+c`; substituting into the first, `2c ≥ a+4b ≥ a + 2(4a+c) = 9a + 2c`, i.e. `0 ≥ 9a`. But `a = R_{xy} = e(Q−{x,y}) ≥ 1`. Contradiction. ∎

**Corollary A3a (the negative finding, in the desk's language).** The bound system of the tower memo §4.2 is not merely *feasible* — the exact identities show that a transitive extreme triple **always** carries a private element (`X > 0`), i.e. some element whose only predecessor is a single minimum. Therefore no argument using only the three minimum-pair inequalities and the first-element decomposition can close Gap A; the "spread" must come from the private elements and their interactions. Machine: 3 759/3 759 extreme triples at `n ≤ 9` have `X > 0` (`ga_census.py`).

### 2.4 A4: the early/late dichotomy

**Proposition A4.** Let `m` be a minimum with `T_m > E/3`. Then `λ(m,r) ≥ 2/3` for every `r` incomparable with `m`. Consequences: (a) at most two minima of a naive-tight poset have `T > E/3`, and if two do then every other minimum has `T < E/3`; (b) in a naive-tight poset with **exactly three** minima carrying the transitive order `m₁ → m₂ → m₃` of A1, one has `T_{m₁} ≤ E/3`, `T_{m₂} ≤ E/3`, `T_{m₃} ≥ E/3` — so the last minimum is the only one that can be "late".

*Proof.* `{first = m} ⊆ {m<r}`, so `λ(m,r) ≥ T_m/E > 1/3`; by naive-tightness `λ(m,r) ≥ 2/3`. For (a): the `T`'s sum to `E`. For (b): `λ(m₁,m₂) ≤ 1/3` and `λ(m₂,m₃) ≤ 1/3` give `T_{m₁}, T_{m₂} ≤ E/3`, and `T_{m₃} = E − T_{m₁} − T_{m₂}`. ∎

### 2.5 Reduction A: Gap A from the wash-out lemma

**The wash-out lemma (W).** *Let `P` be a finite poset, `z ∉ P`, and `C` an up-set of `P`. Let `Q = P ∪ {z}` with `z < c` for every `c ∈ C` and `z` incomparable with every element of `P∖C`. If `Q` is naive-tight and `P` has a pair strictly inside `(1/3,2/3)`, then `Q` is a tower.*

Equivalently, in the form used below:

> **(W″)** If `Q` is naive-tight and **not** a tower, then `Q−m` is naive-tight for every minimum `m` of `Q`.

(The equivalence is literal: `Q−m` is `P` for `P = Q−m` and `C = up(m)`, an up-set of `P`; the two statements are contrapositives of each other.)

**Theorem A5 (reduction A).** Assume (W) and IH. Then no naive-tight poset of order `n` has three or more minima. Hence Gap A holds for all `n`, and in particular the `≥ 4`-minima case (Gap C) is empty.

*Proof.* Let `Q` be naive-tight of order `n` with `|Min(Q)| ≥ 3`.

*Step 1.* For every minimum `m`: `Q−m` is naive-tight. Indeed if `Q−m` had an interior pair, (W) would make `Q` a tower; towers have at most two minima.

*Step 2.* By IH each `Q−m` is a tower (`|Q−m| = n−1 < n`). Since `Min(Q)∖{m} ⊆ Min(Q−m)`, each `Q−m` has at least two minima, hence **exactly** two, hence `Q−m = V₃ ⊕ R''_{m}` and `Min(Q−m) = {x_m, y_m}`.

*Step 3.* Fix `m` and write `P = Q−m = V₃ ⊕ R''` with `V₃ = {x isolated, y<z}`. Since `m` is a minimum, `C := up(m) ∩ P` is an up-set of `P` and `Q = P + m` below `C`. Because `Min(Q) ⊇ {m} ∪ Min(P)`, and `Min(P)` are still minimal in `Q`, we have `C ∩ Min(P) = ∅`, i.e. `m ≮ x` and `m ≮ y`. As `C` is an up-set, `C ⊆ {z} ∪ R''`, and there are two cases.

*Case (ii): `m ≮ z` (so `C ⊆ R''`).* Then `z`'s only predecessor in `Q` is `y`. Apply step 1 and step 2 to the minimum `y`: `Q−y` is a tower. But `z` is minimal in `Q−y` and `z ∉ Min(Q)`, and `m, x` are minima of `Q` hence of `Q−y`, so `Min(Q−y) ⊇ {m,x,z}` has three elements — a tower has at most two. Contradiction.

*Case (i): `m < z` (so `z ∈ C`, `C = {z} ∪ C''`).* Consider `Q−x`. First, `Min(Q−x) = {m,y}`: no element of `Q∖{m,x,y}` is above only `x` (`x` is incomparable with `y` and `z`, and below every element of `R''`, which is also above `m` and `y`). So `Q−x` is a tower with exactly two minima and its bottom block is `B = {m, y, e}` with exactly one relation, `B` a cut of `Q−x`. Now `z` is above both `m` and `y`, so `z ∉ B` (a `V₃` block has one relation, and `m<z`, `y<z` are two). Hence `e ≠ z`, so `e ∈ R''`; and the cut property gives `e < z` in `Q−x`, hence in `Q` — while `z < e` in `Q = V₃ ⊕ R''`. Contradiction. ∎

**Remark A5a (what A5 does and does not use).** A5 uses (W) only through step 1, and the rest is pure tower structure: the "isolated point" `x` is *not* isolated in `Q` (it lies below `R''`), and the proof never needs it to be. The two contradictions are (ii) "a third minimum of `Q−y`" and (i) "an element of `R''` below `z` and above `z`". Both are exact.

### 2.6 Machine evidence for Gap A

* **Extreme triples.** All posets of order `4..9` with exactly three minima whose three minimum-pairs are all extreme: **0, 0, 2, 23, 264, 3 470** (`n = 4..9`; total 3 759, matching `checks_gapA.py`). Every one has an interior pair, and every one has `X > 0` (`ga_census.py`, `ga-anatomy-OUTPUT.txt`).
* **A two-minima face always exists** inside an extreme triple: of the six patterns `(1[Z_x=∅], 1[Z_y=∅], 1[Z_z=∅])` over the 3 759 witnesses, the counts are `(0,1,1)` 1 477, `(1,0,1)` 742, `(0,1,0)` 253, `(1,1,0)` 868, `(0,0,1)` 319, `(1,0,0)` 100 — and **`(0,0,0)` never occurs**. So in every extreme triple some `Q−m` has exactly two minima, which is independent evidence that the `k = 3` case is *not* structurally isolated from `k = 2`.
* **Direct check at `n ≤ 9`** (tower memo check B, reproducible): 115 110 posets with `|Min| ≥ 3`, **0** without an interior pair.
* **Extreme quadruples.** Posets of order `≤ 9` containing four pairwise incomparable minima with all six pairs extreme: **0** (at `n = 9`, 38 743 posets have `|Min| ≥ 4`, none has such a quadruple). So the `≥ 4`-minima case is *not reachable by the `n ≤ 9` census*, and Gap C cannot be verified there — it is closed only through A1 + A5.
* **The quadruple is realizable at `n = 15`** and not below in the chain family: the disjoint union of chains of lengths `1,2,4,8` has 15 elements, four minima, and minimum-pairs `1/3, 1/5, 1/9, 1/3, 1/5, 1/3` — all extreme (`ga-chainwitness-OUTPUT.txt`), with 16 interior pairs and `b = 7/15`. The length condition `l_{i+1} ≥ 2l_i` forces `1+2+4+8 = 15`.

---

## 3. K6

Throughout, `Q` is naive-tight with exactly two minima `a,b`, `R = Q∖{a,b}`, and `A = up(a)∩R`, `B = up(b)∩R`, `A' = A∖B`, `B' = B∖A`, `C = A∩B` are the GAPB/BI objects: `A', B'` are disjoint down-sets with `A' ⊥ B'` pointwise, `C` is an up-set, `R = A' ⊔ B' ⊔ C`, `A ∪ B = R`.

### 3.1 The case split

`Min(R) ⊇ Min(A') ∪ Min(B')` and `Min(R) ⊆ A' ∪ B' ∪ C`. The three configurations below are exhaustive for *every* two-minima poset, and `|Min(R)| ≥ 2` is automatic in cases 2 and 3 (because `Min(A')` and `Min(B')` are then non-empty and lie in disjoint down-sets):

1. `A' = B' = ∅` (then `A = B = R`);
2. exactly one of `A', B'` non-empty (`A = R` or `B = R`);
3. both non-empty (then `Min(A')`, `Min(B')` are both non-empty).

### 3.2 K1: case 1 is closed

**Proposition K1.** If `A' = B' = ∅` then `λ(a,b) = μ(∅)/E = e/2e = 1/2`, so `Q` is not naive-tight.

*Proof.* `E = μ(A')+μ(B') = 2μ(∅) = 2e` and `λ(a,b) = μ(A')/E`. ∎
Machine: 405/405 instances at `n ≤ 8` give exactly `1/2` (`ga_k6cases.py`).

### 3.3 K2: the two-tower block theorem (case 3)

**Proposition K2.** Suppose `Min(A') = {m₁}` and `Min(B') = {m₂}` (singletons) and both `Q−a` and `Q−b` are towers. Then

```
Q = ( {a<m₁} ⊔ {b<m₂} ) ⊕ W          and        λ_Q(a,b) = 1/2 ,
```

so `Q` is not naive-tight.

*Proof.* `Q−a` is a tower with `Min(Q−a) = {b} ∪ Min(A') = {b,m₁}`, hence `Q−a = V₃ ⊕ W` with bottom block `B_a = {b, m₁, e}`, exactly one relation, and `B_a` a cut. Now `m₂ ∈ Min(B') ⊆ R`. If `m₂ ∉ B_a`, then the cut gives `m₁ < m₂`, contradicting `A' ⊥ B'` (and `b < m₂` is consistent). Hence `m₂ = e` and `B_a = {b,m₁,m₂}`; the single relation inside is `b<m₂` because `b<m₂` holds, `b⊥m₁`, `m₁⊥m₂`. Symmetrically the bottom block of the tower `Q−b` is `{a,m₁,m₂}` with the single relation `a<m₁`. Both blocks are cuts, and they leave the same remainder `W = Q∖{a,b,m₁,m₂}`, so every element of `{a,b,m₁,m₂}` is below every element of `W`; the relations inside `{a,b,m₁,m₂}` are exactly `a<m₁`, `b<m₂` (the other four pairs are incomparable by `a⊥b`, `A'⊥B'`). Hence `Q = ({a<m₁} ⊔ {b<m₂}) ⊕ W`. By Prop. 1, `λ_Q(a,b) = λ_{({a<m₁} ⊔ {b<m₂})}(a,b)`, and in the disjoint union of two 2-chains the two bottoms are ordered `1/2`–`1/2` (the first element is from the `a`-chain or the `b`-chain with probability `2/4`). ∎
Machine: 1 661 instances with singleton `Min(A'), Min(B')` at `n ≤ 8`; 8 of them have both one-deletions towers, and all 8 satisfy `λ(a,b) = 1/2` and the structural identity above (`ga_k6cases.py`, 0 failures).

### 3.4 Reduction K: K6 from the wash-out lemma

**Theorem K3 (reduction K).** Assume (W) and IH. Then `K6` holds: a naive-tight `Q` with exactly two minima has `|Min(R)| = 1`.

*Proof.* Suppose `|Min(R)| ≥ 2`.

*Step 0 (towers).* If `Q` is a tower then `Q = V₃ ⊕ Q''` (two minima, so the first block is `V₃`) and `R = Q∖{a,b} = • ⊕ Q''` (`a,b` are the `V₃` block's minima, `Q''` everything above, and the third element `c` of the block is above one of them and below `Q''`), so `|Min(R)| = 1` — contradiction. Hence `Q` is not a tower.

*Step 1.* By (W″), `Q−a` and `Q−b` are naive-tight; by IH (order `n−1`) both are towers. Hence `|Min(A')| ≤ 1` and `|Min(B')| ≤ 1`, because `Min(Q−a) = {b} ∪ Min(A')` and `Min(Q−b) = {a} ∪ Min(B')` and a tower has at most two minima.

*Step 2 (the three cases).*

* If `Min(A') = ∅`: then `b < R` (`Q−a = •⊕R` and Prop. 2), so `Min(Q−b) = {a} ∪ Min(R)` — an element of `R` is minimal in `Q−b` exactly when it is minimal in `R`, because `b` is below all of `R` and nothing else is removed. That is `1 + |Min(R)| ≥ 3` minima, so `Q−b` is not a tower — contradicting step 1. The same argument with `a ↔ b` kills `Min(B') = ∅`.
* Hence `Min(A') = {m₁}` and `Min(B') = {m₂}`, and K2 gives `Q = ({a<m₁} ⊔ {b<m₂}) ⊕ S` with `λ(a,b) = 1/2`, so `Q` is not naive-tight — contradiction.

Every branch contradicts `|Min(R)| ≥ 2`. ∎

**Remark K3a (why the case analysis is so short).** The whole weight is carried by step 1, i.e. by (W). Once `Q−a` and `Q−b` are *towers*, the three possible shapes are decided by `|Min(Q−a)| ≤ 2` and by the fact that a second minimum of `R` survives into `Q−b`. In particular the awkward configuration `Q = {a,b} ∪ V₃ ⊕ R''` with `b < R`, `a < A ⊆ R''` (in which `Q−a = •⊕R` is a tower but `Q−b` has three minima `a,x,y`) never needs its own analysis: it is refuted by `Q−b`. It is recorded for the record as the family **(K6-α)** and verified separately over all towers `R''` with `|R''| ≤ 14` — 2 318 members, every one with an interior pair, 0 naive-tight (`ga-k6alpha14-OUTPUT.txt`).

### 3.5 Machine evidence for K6

* `|Min(R)| ≥ 2` instances at `n ≤ 8`: **9 791** of the 10 818 two-minima posets (registry: both `A',B'` non-empty 4 441, exactly one non-empty 5 033, both empty 317 — the last being case 1 and all at `λ(a,b) = 1/2`). None is naive-tight (`ga_k6cases.py`, `bi_scan.py` to `n = 10`).
* `bi_scan.py 10` (BI memo): 1 009 630 star-checked pairs, 9 naive-tight two-minima posets at order 10, all with `|Min(R)| = 1`.
* K6 is *hypothesis-free* in the verified range: no naive-tight two-minima poset of order `≤ 10` has `|Min(R)| ≥ 2`.

---

## 4. The wash-out lemma (W)

### 4.1 Statement and equivalent forms

> **(W).** Let `P` be a finite poset, `C` an up-set of `P`, and `Q = P ∪ {z}` with `z` below exactly `C`. If `Q` is naive-tight and `P` has a pair strictly inside `(1/3,2/3)`, then `Q` is a tower.

> **(W′).** If `Q` is naive-tight of order `n`, `z ∈ Min(Q)`, and `Q−z` has an interior pair, then `Q` is a tower.
> **(W″).** If `Q` is naive-tight and not a tower, then `Q−m` is naive-tight for every `m ∈ Min(Q)`.

(W) ⟺ (W′) because every `P = Q−z` arises with `C = up(z)` an up-set; (W′) ⟺ (W″) contrapositively.

Two immediate consequences, cheap but worth recording:

* If `Q` has a **unique** minimum `z` then `Q = • ⊕ (Q−z)` (Prop. 2) and `λ_Q = λ_{Q−z}` on `Q−z`, so `Q−z` is naive-tight; hence (W) is *trivially true* for `|Min(Q)| = 1`.
* In every verified instance of (W) the tower is `V₃ ⊕ rest` with `z` the *chain bottom* of the first block; then `Q−z = (2-antichain) ⊕ rest`, which does have an interior pair (`1/2` on the antichain). So the hypothesis of (W) is non-vacuous and its instances are exactly the "delete the chain bottom of a `V₃` block" configurations.

### 4.2 Exact formula behind (W)

For `Q = P + z` below `C`, put `D = P∖C` (a down-set of `P`) and for `L ∈ LE(P)` let `γ(L) = max{t : L[0..t−1] ⊆ D}` (the length of the maximal prefix inside `D`; `γ = |D|` if `L` stays in `D`). Then the insertion count is

```
e(Q) = Σ_{L∈LE(P)} (γ(L)+1),       N_Q(u<v) = Σ_{L∈LE(P), u<v} (γ(L)+1)   (u,v ∈ P),
```

because `z` may be placed in any of the gaps `0..γ(L)`. So (W) says: *the tilt of `LE(P)` by the "prefix-in-`D`" statistic `γ+1` can move every interior pair of `P` out of `(1/3,2/3)` only when `Q` is a tower.* This is the one-deletion analogue of the BI "tilt identity" (BI Thm 3.3), with one up-set instead of two.

### 4.3 Verification

`ga_washout.py` enumerates **all** posets `P` of order `2..8` and **all** up-sets `C` of each, builds `Q`, and classifies `Q` exactly (`tl.classify`, ideal/filter subset DP).

```
|P| <= 8 :  (P,C) pairs 605 059 ;  naive-tight Q  92 ;  P with interior pair  36  ->  36 towers, 0 exceptions
|P| <= 7 :  (P,C) pairs  54 721 ;  naive-tight Q  61 ;  P with interior pair  24  ->  24 towers, 0 exceptions
```

The `|P| ≤ 7` row is the **gate**: 24 is exactly the count of GAPB's `gapB_onestep.py` ("24 wash-outs, all towers"), so the two enumerations are the same object. The `|P| ≤ 8` row is 605 059 insertions and 36 hypotheses, all towers. Both rows also produce only naive-tight `Q` of order `≤ 9`, and every naive-tight poset of order `≤ 9` is a tower (tower memo check A: 19 posets, all towers), so the "all towers" statement in the tables is not an extra assumption.

`ga_reduction.py wa 12` verifies the tower-side residual of §2.5 directly: over all towers `P = V₃ ⊕ R''` with `|P| ≤ 12` and all up-sets `C` with `C ∩ Min(P) = ∅`, the poset `Q = P + z` has an interior pair in **675/675** cases.

### 4.4 The structural cores of the two reductions, verified

None of the reduction proofs' work is hidden in (W): everything *after* step 1 is pure tower structure, and that part is checkable without any naive-tightness hypothesis. `ga_core_checks.py` does exactly that.

* **(A5 core.)** A5's steps 1–3 use only "`Q−m` is a tower for **every** minimum `m` of `Q`" and derive a contradiction. Verified: of the **9 754** posets of order `≤ 8` with `|Min| ≥ 3`, **none** has all its minimum-deletions towers (`n = 4..8`: 4, 24, 145, 1 058, 9 754 posets, 0 exceptions). So the contradiction is structural, not a numerical coincidence.
* **(K3 core.)** K3 uses only "`Q−a` and `Q−b` are both towers". Verified: of the two-minima posets of order `≤ 8` with both one-deletions towers (**33** of them), **20 have `|Min(R)| = 1`** and **all 13 remaining ones have `λ(a,b) = 1/2`** — exactly the K2 shape, so the case analysis is exhaustive and none of the 33 is naive-tight.

### 4.5 What does *not* work (recorded so no later desk re-tries it)

* **The "cross-minimum pair" certificate for K6 is false.** For `m₁ ∈ Min(A')`, `m₂ ∈ Min(B')` one might hope `λ(m₁,m₂)` is always interior. `ga_k6probe.py` (`n ≤ 8`, 4 441 instances with `A',B'` both non-empty): of the **9 177** such pairs, **2 647 are extreme** (values `2/3`, `3/10`, `3/4`, `10/13`, `4/5` occur). So K6 cannot be closed by a statement about `Min(A') × Min(B')` alone; it needs the one-deletion structure, i.e. (W).
* **One-element monotonicity of `b` is false**, so (W′) cannot come from monotonicity: `b(V₃) = 1/3`, while deleting the chain bottom leaves a 2-antichain with `b = 1/2` (GAPB §5).
* **`b(Q) ≥ b(R)` is false** under the two-minima deletion: of the 7 215 two-minima posets at `n ≤ 8` with `R` having an incomparable pair, **1 622** have `b(Q) < b(R)`, worst `b(Q)/b(R) = 23/30` (BI memo, `bi_mono.py`). Only the threshold `1/3` is protected — which is exactly what K6 + R2 say.
* **The local three-minima squeeze cannot be made to work** (A3): the exact decomposition is `E = 2S + X` with `X > 0` in **every** extreme triple, so the infeasible system of A3 never applies to a real witness. Any proof of Gap A must use the private elements (`X > 0`) and hence the tower structure — as A5 does.
* **A local "≥ 4 minima" count cannot work**: four pairwise incomparable minima with all six pairs extreme exist (the `1+2+4+8` chain union at `n = 15`, `ga_reduction.py`), even though none exists at `n ≤ 9`. So Gap C cannot be closed by showing the quadruple impossible; it is closed only through A1 + A5.
* **No uniform syntactic certificate exists for the Gap-A witness.** `ga_certsearch.py` classifies every interior pair of every witness by the tuple `(mask of minima below u, mask below v, u private?, v private?, u minimal in S?, v minimal in S?, sign of level comparison)` and intersects over all 289 witnesses at `n ≤ 8`: **no descriptor is interior in all of them** (the best covers 90/289). So the interior pair is genuinely position-dependent, not a fixed shape — another reason a local proof cannot exist.

---

## 5. The derived chain

The whole of both targets, displayed as one chain. `⇒` is proved here, `⇐` is (W).

```
                       Q naive-tight,  |Min(Q)| = k
                                   |
        +--------------------------+---------------------------+
        |                          |                           |
      k = 1                      k = 2                       k >= 3
        |                          |                           |
  Q = • (+) (Q-m)            R = Q\{a,b}                3 pairwise incomparable
  [Prop 2, PROVED]                 |                    minima, A1 => transitive
                                   |                    m1 -> m2 -> ... -> mk
                        +----------+----------+                |
                        |                     |          (W) => Q-m naive for
                   |Min(R)| = 1        |Min(R)| >= 2        every minimum m
                        |                     |                |
                R tower by IH,          (W) => Q-a, Q-b     IH => Q-m a tower
                Tower Theorem           naive => towers     with exactly 2 minima
                        |                     |                |
                Q = V3 (+) (R-c)        K1 / K2 / step-2      IH => Q = V3 (+) R''
                [PROVED]                => contradiction      and then A5's two
                        |                     |               cases => contradiction
                        +---------------------+----------------------+
                                              |
                                     Q is a tower  (all k)
                                              |
                              tight <=> tower of •/V3  [Thm A + this]
```

and, on the residue side,

```
  (W)  <=>  (W'')  "a naive-tight non-tower loses no interior pair when a minimum is deleted"
   |
   +--> Gap A  (Theorem A5: steps 1-3, using only tower structure)
   +--> K6     (Theorem K3: steps 0-2, using Prop. 2, K1, K2)
   +--> [with R2 = the Case-beta statement for general R]  B-I  -->  the full theorem
```

---

## 6. Faces (every entry computed by the rigs)

**Gap-A faces** (`ga_census.py 9`; `posets` = `A000112(n)`).

| n | posets | `\|Min\|=3` | extreme triples | of which have an interior pair | of which have `X>0` | `\|Min\|≥4` | extreme quadruples |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 16 | 3 | 0 | 0 | 0 | 1 | 0 |
| 5 | 63 | 15 | 0 | 0 | 0 | 5 | 0 |
| 6 | 318 | 88 | 2 | 2 | 2 | 33 | 0 |
| 7 | 2 045 | 642 | 23 | 23 | 23 | 271 | 0 |
| 8 | 16 999 | 5 828 | 264 | 264 | 264 | 2 868 | 0 |
| 9 | 183 231 | 66 612 | 3 470 | 3 470 | 3 470 | 38 743 | **0** |

**Three-minima identity faces** (`ga_faces2.py 8`, one line per order, no cumulation).

| n | `\|Min\|=3` | identity failures | `X>0` | `X=0` | all `Z_m>0` | some `Z_m=0` | all `Z_m=0` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 3 | 0 | 1 | 2 | 0 | 3 | 2 |
| 5 | 15 | 0 | 8 | 7 | 0 | 15 | 7 |
| 6 | 88 | 0 | 60 | 28 | 1 | 87 | 28 |
| 7 | 642 | 0 | 502 | 140 | 9 | 633 | 140 |
| 8 | 5 828 | 0 | 4 965 | 863 | 122 | 5 706 | 863 |
| Σ | 6 576 | **0** | 5 536 | 1 040 | 132 | 6 444 | 1 040 |

**K6 faces** (`ga_faces2.py`, two-minima posets in the `(R,A',B')` normal form, one line per order).

| n | `(R,A',B')` pairs | `\|Min(R)\|≥2` | both `A',B'` | exactly one | both empty | naive-tight with `\|Min(R)\|≥2` | case 1 (`λ=1/2`) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 0 | 0 | 0 | 0 | 0 | 1 |
| 4 | 8 | 5 | 1 | 3 | 1 | 0 | 2 |
| 5 | 37 | 28 | 9 | 16 | 3 | 0 | 5 |
| 6 | 201 | 168 | 66 | 91 | 11 | 0 | 16 |
| 7 | 1 241 | 1 090 | 475 | 568 | 47 | 0 | 63 |
| 8 | 9 329 | 8 500 | 3 890 | 4 355 | 255 | 0 | 318 |
| Σ | 10 818 | 9 791 | 4 441 | 5 033 | 317 | **0** | 405 |

(The `(R,A',B')` enumeration counts one representative per integer-ordered pair of disjoint down-sets, so it over-counts mirror pairs exactly as `bi_scan.py` does; the `case 1` column counts *all* `A'=B'=∅` instances, of which only those in the `both empty` column have `|Min(R)| ≥ 2`.)

**Wash-out faces** (`ga_washout.py 8`) and the tower residual (`ga_reduction.py`).

| object | count |
|---|---:|
| `(P,C)` insertions, `\|P\| ≤ 8` | 605 059 |
| naive-tight `Q` produced | 92 (all towers) |
| (W) hypotheses (`P` interior) | 36 |
| (W) conclusions (towers) | **36** |
| `(P,C)` insertions, `\|P\| ≤ 7` (gate) | 54 721 |
| (W) hypotheses at `\|P\| ≤ 7` (gate: 24) | **24**, 24 towers |
| tower residual `P = V₃⊕R''`, `\|P\| ≤ 12`, `C ∩ Min(P) = ∅` | 675, all with an interior pair |
| `(K6-α)` family, `\|R''\| ≤ 14` | 2 318, all with an interior pair, 0 naive |
| **A5 core**: posets `\|Min\| ≥ 3`, order `≤ 8` | 9 754 |
| … of which all minimum-deletions are towers | **0** |
| **K3 core**: two-minima posets, `Q−a` and `Q−b` both towers, order `≤ 8` | 33 |
| … of which `\|Min(R)\| = 1` | 20 |
| … of which `λ(a,b) = 1/2` (K2 shape) | **13** (all the rest) |

---

## 7. State of the ALL-N PROGRAMME

**What is now proved.** The unconditional theorems `{A1, A2, A3, A4, K1, K2}` together with the two *reductions* `{A5, K3}` (each conditional only on (W) and the induction hypothesis), on top of the reused `{Prop. 1, Prop. 2, Prop. 4, Prop. 5, Tower Theorem}`. In particular:

* **Gap A and Gap C are no longer separate obstructions.** By A1 the minima of a naive-tight poset are totally ordered by shortness for every `k`; by A5 (from (W)) a naive-tight poset cannot have three minima. So `≥ 3` minima is empty, and `≥ 4` minima never needs its own argument.
* **K6 is proved from (W)** by a case analysis whose non-tower content is Prop. 2, K1 and K2 — no new input.
* The **induction structure** of the programme is unchanged: central split (Prop. 5 + Prop. 1) → no central element → `|Min| ≥ 2` → `|Min| = 2` (K6 + R2) or `|Min| ≥ 3` (A5).

**What remains — one lemma.**

> **(W)** *a one-minimum insertion that destroys all interior pairs of its base has a tower as its result.*

(W) is verified for all bases of order `≤ 8` (36/36 hypotheses, all towers), and 24/24 at `≤ 7` (the GAPB gate). Its instances are exactly "delete the chain bottom of a `V₃` block", which is why it looks rigid; but no proof is in hand. The exact formula behind it is §4.2: the tilt is by the "prefix-in-`D`" statistic `γ+1`, with `D = P∖C` a down-set, and the question is whether that tilt can push *every* interior pair of `P` out of `(1/3,2/3)` without `Q` being a tower.

Two smaller, *independent* residues remain for the complete theorem:

* **R2** (Case β for a general `R`): `|Min(R)| = 1`, `A = R` or `B = R`, `λ(a,b) = 1/(2+X/e)`, and `Q` naive-tight. Proved for towers (`|R| ≤ 14`), open for general `R`; it is the residue `R2` of the BI memo (8.0 % of `n ≤ 8` instances).
* **R3** (`C = ∅` with every interior pair of `R` crossing `A' × B'`): 0.3 % at `n ≤ 8`; untouched here.

So the honest one-line state is

```
tight => tower   <=>   (W)  +  R2  +  R3 ,
```

with `R3` a thin shuffle-computation and `R2` the Case-β statement; **(W) is the load-bearing one and it is now the only statement of the programme that is neither proved nor a restatement of an older residue.** Note that (W) alone already gives K6 and Gap A, so the programme's "hard direction" is now *one lemma plus two bookkeeping residues*, not three gaps.

### Lean shape

Closed sorry-free by this memo (all finite/cardinality arguments over `Finset`/`Fintype`):

* `Prop. 1, 2, 3, 4, 5, Tower Theorem` (reused, already Lean-ready per the earlier memos) — plus the tournament fact of **A1** (`fin_cases` on 4 vertices + acyclicity ⇒ transitivity).
* **A2**: the three-minima insertion count. Two lines of `Finset`-cardinality: `e(Q) = Σ_{m∈Min} e(Q−m)` and `T_i = A_i + X_i` with `Z_m` defined as a `Finset` filter; `E = 2S + X` is `ring`.
* **A3**: pure arithmetic on positive integers (`linarith` after clearing denominators), with `a = e(Q−{x,y}) ≥ 1` supplying the strict inequality.
* **A5** and **K3**: case bashes over the block decompositions of `V₃ ⊕ R''` (decidable, `List Block`), plus Prop. 2 for the "unique minimum" steps. K2 is one `Finset`-cardinality computation in the disjoint union of two 2-chains.
* `tight_of_tower` (Theorem A of the tower memo) already proved.

Remaining `sorry`s after this memo: exactly three —

```
sorry washout : (P : Poset) (C : UpSet P) (hQ : NaiveTight (P + z))
                (hP : HasInteriorPair P) -> IsTower (P + z)          -- (W)
sorry case_beta_general : ...                                        -- R2
sorry cross_shuffle    : ...                                         -- R3
```

with the *conditional* theorems `washout -> gap_A`, `washout -> K6` and `washout + case_beta + cross_shuffle -> tight_iff_tower` all formalizable now. This replaces the previous shape (Lemma I + Gap A + Gap C as three separate open statements) by **one** open statement plus two named bookkeeping residues.

---

## 8. Ledger of claims

| # | claim | status |
|---|---|---|
| 1 | Short tournament on `k ≥ 3` pairwise incomparable minima is transitive (A1) | **PROVED** |
| 2 | `E = T_x+T_y+T_z = 2S+X`, `T_i = A_i+X_i`, `T_i = A_i ⟺ Z_i = ∅`, `N(x<y) = T_x+N_{Q−z}(x<y)` (A2) | **PROVED** + 6 576/6 576 at `n ≤ 8` |
| 3 | `X = 0` ⇒ the transitive triple `≤ 1/3` is inconsistent; every extreme triple has `X > 0` (A3) | **PROVED** + 3 759/3 759 at `n ≤ 9` |
| 4 | `T_m > E/3` ⇒ `λ(m,r) ≥ 2/3` on all incomparables (A4) | **PROVED** |
| 5 | `(W) + IH` ⇒ Gap A, hence `≥3` minima empty and Gap C empty (A5) | **PROVED** reduction |
| 6 | `A'=B'=∅ ⇒ λ(a,b) = 1/2` (K1) | **PROVED** + 405/405 |
| 7 | two-tower block theorem ⇒ `Q = (2-chain⊔2-chain)⊕S`, `λ(a,b)=1/2` (K2) | **PROVED** + 8/8 |
| 8 | `(W) + IH` ⇒ K6 (K3) | **PROVED** reduction |
| 9 | Wash-out lemma (W) | **OPEN** — 36/36 at `|P| ≤ 8`, gate 24/24 at `|P| ≤ 7` |
| 10 | Every poset of order `≤ 9` with `|Min| ≥ 3` has an interior pair | **VERIFIED** (115 110 posets, 0 exceptions; tower memo check B) |
| 11 | No poset of order `≤ 9` has an extreme minimum-quadruple | **VERIFIED** (0 at `n ≤ 9`; the quadruple exists at `n = 15`) |
| 12 | `(K6-α)` family always has an interior pair | **VERIFIED** (2 318 members, `|R''| ≤ 14`) |
| 13 | K6 has no witness at `n ≤ 10` | **VERIFIED** (`bi_scan`) |
| 14 | Tower residual of A5 (`P = V₃⊕R''`, `C ∩ Min(P)=∅`) always has an interior pair | **VERIFIED** (675/675, `|P| ≤ 12`) |
| 15 | A5's structural core: no poset with `\|Min\| ≥ 3` of order `≤ 8` has all minimum-deletions towers | **VERIFIED** (9 754 posets, 0 exceptions) |
| 16 | K3's structural core: two-minima posets with both one-deletions towers have `\|Min(R)\| = 1` or `λ(a,b) = 1/2` | **VERIFIED** (33 posets: 20 + 13) |

---

## 9. Reproduction

```bash
cd C:/Users/user/shop4/data/tower-lemma-1206
python ga_identities.py 8        # A2 identities, all 6576 three-minima posets (4.2 s)
python ga_census.py 9            # Gap-A faces, extreme triples and quadruples (22.1 s)
python ga_anatomy.py 9           # X>0, two-minima-face pattern, anatomy (17.5 s)
python ga_certsearch.py 8        # no uniform syntactic certificate for the witness
python ga_faces2.py 8 8          # per-order faces tables of §6 (5.4 s)
python ga_k6cases.py 8           # K1 / K2 / case counts (2.6 s)
python ga_k6probe.py 8           # counterexample search for the cross-minimum certificate
python ga_k6alpha.py 14          # the (K6-alpha) family, all towers |R''|<=14 (19.5 s)
python ga_core_checks.py 8       # the structural cores of A5 and K3 (order <= 8)
python ga_reduction.py           # the 1+2+4+8 chain witness (0.2 s)
python ga_reduction.py wa 12     # tower residual of A5, |P|<=12 (0.5 s)
python ga_washout.py 8           # (W): 605 059 insertions, |P|<=8 (247 s)
```

Gates: `lvl{n}.bin` has `A000112(n)` records (16, 63, 318, 2 045, 16 999, 183 231 at `n = 4..9`); the extreme-triple counts `0,0,2,23,264,3470` reproduce `checks_gapA.py` (3 759); the wash-out hypothesis count 24 at `|P| ≤ 7` reproduces `gapB_onestep.py`; `E = μ(A')+μ(B')` and the pair identities are re-derived from scratch in every run (`ga_identities.py`: 0 mismatches).

Runtimes (wall clock, this box, in-shell): `ga_washout.py 8` 247 s; `ga_census.py 9` 22.1 s; `ga_k6alpha.py 14` 19.5 s; `ga_anatomy.py 9` 17.5 s; `ga_faces2.py 8 8` 5.4 s; `ga_identities.py 8` 4.2 s; `ga_k6cases.py 8` 2.6 s; `ga_k6probe.py 8` 2.2 s; `ga_reduction.py wa 12` 0.5 s.
