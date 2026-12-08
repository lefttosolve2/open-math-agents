# THE TWO-MINIMA NORMAL FORM — GAP B OF THE TOWER LEMMA

**Desk:** SHOP4 theorem-crafting desk 2 (tower theorem, Gap B), 2026-12-06.
**Status: PROVED-PARTIAL.** Gap B is reduced to one named lemma — *interior-pair inheritance* (Lemma I below) — with everything else proved for all `n`: the exact insertion ("fiber") lemma, the singleton-`Min(R)` trichotomy, and the **Tower Theorem** (the two-minima normal form for the case where `R = Q∖{a,b}` is a tower), which is proved here in full and machine-checked on all 14 028 tower pairs with `|R| ≤ 14` (i.e. all `n ≤ 16`).
**Work files:** `C:/Users/user/shop4/data/tower-lemma-1206/` (`gapB_*.py`, `gapB-*.json`, `gapB-*-OUTPUT.txt`, `faces-gapB-1206.json`).
**Ground truth:** frozen core `data/theattempt-1213q/desk13q_w.exe` (black box), independent Python re-implementation `tl.py`; exhaustive level bins `data/fence-1206/lvl3..10.bin`; the core-emitted witness files `core9-witness.bin` (n=10), `core10-witness.bin` (n=11), `fence-1206/wit87.bin` (n=13).
**Write-time anchor (zone law):** epoch 1 796 566 124 = 2026-12-06T14:08:44Z.
**Literature anchor:** A. Gupta, arXiv:2607.23926 — equality locus `b(Q)=1/3` is the tower family through n = 14 (128 classes); the width-two case is Aigner (1985), *A note on merging*, Order 2, 257–264.

---

## 0. Verdict and status table

| # | item | status |
|---|---|---|
| 1 | **Fiber (insertion) lemma.** With `R = Q∖{a,b}`, `A = up(a)∩R`, `B = up(b)∩R`, `e = e(R)`, and `α(L)`/`β(L)` the positions of the first `A`/`B` element in `L ∈ LE(R)`, `X = Σ_L α(L)`, `Y = Σ_L β(L)`: `e(Q) = 2e + X + Y`, `#{a first} = e + Y`, `#{b first} = e + X`, and `λ(a,b) = (e+Y)/(2e+X+Y)` | **PROVED**, all `n` |
| 2 | **Structure.** `A ∪ B = R`; `a⊥r ⇒ b<r` and `b⊥r ⇒ a<r` | **PROVED**, all `n` |
| 3 | **Singleton trichotomy** (`Min(R) = {c}`): `c ∈ A∩B ⇒ λ(a,b) = 1/2`; `c ∈ A∖B ⇒ λ(a,b) ≥ 2/3`; `c ∈ B∖A ⇒ B = R` and `λ(a,b) = e/(2e+X) ≤ 1/3`, with `λ(a,b) = 1/3 ⟺ X = e ⟺ A = R∖{c} ⟺ Q = V₃ ⊕ (R−c)` | **PROVED**, all `n` |
| 4 | **Tower Theorem.** If `R` is a tower of `•`/`V₃` blocks and `A,B` are up-sets with `A∪B = R`, then `Q = {a,b} ∪ R` (a<A, b<B, `a⊥b`) is naive-tight **iff** `{A,B} = {R, R∖{c}}`, `c = min R`; then `Q = V₃ ⊕ (R−c)` | **PROVED**, all `n` (two finite checks + Prop. 8) |
| 5 | **Reduction.** Gap B (two-minima normal form, all `n`) follows from Lemma I + Theorem 3.1 + induction | **PROVED** reduction |
| 6 | **Lemma I (interior-pair inheritance).** If `R = Q∖{a,b}` has a pair strictly inside `(1/3,2/3)`, then so does `Q` | **OPEN**; verified for all `|Q| ≤ 9` (67 891 instances, 0 exceptions); no counterexample exists below `n = 15` (census) |
| 7 | Normal form (N) verified on every tight two-minima poset at `n ≤ 11` (exhaustive `n ≤ 9`; core witnesses `n = 10, 11`; plus 28 witnesses at `n = 13`) | **VERIFIED** |
| 8 | Formula validation (`E = 2e+X+Y`, first-slot counts, pair formula) on all 7 242 posets with `|Min| = 2` at `n ≤ 8`, and on all 14 028 tower pairs `|R| ≤ 14` | **VERIFIED**, 0 failures |

The deliverable is therefore: **Gap B is no longer a black box.** Its entire inductive content is isolated in Lemma I, a single structural statement about pair probabilities; the part of Gap B that involves the actual tower structure of `R` is now a theorem.

---

## 1. The exact insertion ("fiber") lemma

Let `Q` be a finite poset with **exactly two minimal elements** `a, b`. Write `R = Q∖{a,b}`, `m = |R|`, `e = e(R)`, `E = e(Q)`, and

```
A = { r ∈ R : a < r },          B = { r ∈ R : b < r }.
```

Both `A` and `B` are up-sets of `R`. For `L ∈ LE(R)` let

```
α(L) = min{ j : L[j] ∈ A }   (m if A = ∅),
β(L) = min{ j : L[j] ∈ B }   (m if B = ∅),
X = Σ_L α(L),   Y = Σ_L β(L).
```

**Lemma 1.1 (covering).** `A ∪ B = R`.

*Proof.* Let `r ∈ R` and pick `s ∈ Min(R)` with `s ≤ r` in `R`. Since `Q` has exactly two minima `a,b` and `s ∉ {a,b}`, `s` is not minimal in `Q`; all its predecessors in `Q` lie in `{a,b}` (it has none inside `R`), so `a < s` or `b < s`. Then `a < r` or `b < r`. ∎

**Lemma 1.2 (fiber).** Every `L ∈ LE(R)` receives exactly

```
N_L = (α(L)+1)(β(L)+1) + min(α(L),β(L)) + 1
```

linear extensions of `Q` under deletion of `a,b`; hence `E = Σ_L N_L`.

*Proof.* Let `L = (r_0,…,r_{m−1})`. A linear extension of `Q` restricting to `L` is obtained by inserting `a` and `b` into the `m+2` gaps; `a` must precede every element of `A`, i.e. it may occupy gaps `0..α(L)`, and `b` gaps `0..β(L)`. For a pair of distinct gaps `(g_a,g_b)` there is exactly one resulting order, and if `g_a = g_b = g` there are two (`a` before `b`, or `b` before `a`). Hence `(α+1)(β+1)` sequences plus one extra for each common gap `g ≤ min(α,β)`. Every extension of `Q` has a well-defined restriction `L`, so the count is exact. ∎

**Lemma 1.3 (no double prefix).** `min(α(L),β(L)) = 0` for every `L`.

*Proof.* If `min(α,β) = p > 0` then `L[0..p−1]` avoids `A` and `B`, i.e. lies in `R∖(A∪B) = ∅` by Lemma 1.1. ∎

**Theorem 1.4 (first-slot formulas).** With `e = e(R)`:

```
E = 2e + X + Y,     #{extensions with a first} = e + Y,
                    #{extensions with b first} = e + X,
λ(a,b) = (e+Y) / (2e+X+Y),      λ(b,a) = (e+X) / (2e+X+Y).
```

*Proof.* By Lemma 1.3, `N_L = max(α(L),β(L)) + 2`. Summing gives `E = 2e + X + Y`. For fixed `L`, `a` is first iff it is in gap 0 and, when `b` is also in gap 0, it precedes `b`; that is `β(L)+1` possibilities (one for each legal gap of `b`). Summing: `e + Y`. Symmetrically for `b`. Finally, by Proposition 3 of the tower memo, `{a<b} = {a first}` as sets of extensions, so `λ(a,b) = (e+Y)/E`. ∎

**Theorem 1.5 (pair formula).** For `r ∈ R`,

```
N(a<r) = e + Σ_L ( min(α(L), j_r(L)) + 1 ) · (β(L)+1).
```

*Proof.* For fixed `L` with `r` in position `j`, the legal insertions with `a` before `r` are those with `g_a ≤ min(α,j)` and `g_b ≤ β`: `(min(α,j)+1)(β+1)` sequences, plus one extra for each common gap `g ≤ min(α,j,β)`; the last term vanishes by Lemma 1.3. ∎

**Lemma 1.6 (opposite covers).** If `a⊥r` then `b < r`; if `b⊥r` then `a < r`.

*Proof.* Take `s ∈ Min(R)`, `s ≤ r`. If `a < s` then `a < r`, contradiction; so by Lemma 1.1 `b < s ≤ r`. ∎

**Corollary 1.7 (the two relevant up-sets).** With `A' = A∖B` ("above a only") and `B' = B∖A` ("above b only"), the elements incomparable to `a` are exactly `B'`, and the elements incomparable to `b` are exactly `A'`.

---

## 2. The singleton case `Min(R) = {c}`

**Theorem 2.1 (trichotomy).** Let `c` be the unique minimal element of `R`. Then exactly one of the following holds:

1. `c ∈ A∩B`. Then `A = B = R`, `X = Y = 0`, `E = 2e` and `λ(a,b) = 1/2`.
2. `c ∈ A∖B`. Then `A = R`, `X = 0`, `Y ≥ e`, and `λ(a,b) = (e+Y)/(2e+Y) ≥ 2/3`.
3. `c ∈ B∖A`. Then `B = R`, `Y = 0`, `X ≥ e`, and `λ(a,b) = e/(2e+X) ≤ 1/3`.

*Proof.* If `c ∈ A` then, since `A` is an up-set and every element of `R` is above `c`, `A = R`; similarly for `B`. In case 1 every extension `L` starts with `c ∈ A∩B`, so `α = β = 0` and Theorem 1.4 gives `E = 2e`, `λ = 1/2`. In case 2 every `L` starts in `A`, so `α = 0`; and `c ∉ B` gives `β(L) ≥ 1` for every `L` (if `B = ∅` then `β = m ≥ 1`), so `Y ≥ e` and `λ = (e+Y)/(2e+Y) ≥ 2/3`. Case 3 is symmetric. ∎

**Corollary 2.2 (normal form in case 3).** In case 3, `λ(a,b) = 1/3` iff `X = e` iff `α(L) = 1` for every `L ∈ LE(R)`. Since every `L` begins with `c` and `c ∉ A`, `α(L) = 1` for all `L` iff the second element of every extension lies in `A`, iff `Min(R−c) ⊆ A`, iff (A up-set) `A = R∖{c}`. In that case `b < c` and `c < R∖{c}` give `b < R`, and

```
Q = V₃ ⊕ (R−c)      ({a,b,c} is the V₃ with a isolated, b < c).
```

**Corollary 2.3 (orientation).** After relabelling the two minima so that `λ(a,b) ≤ 1/2`, case 2 (`λ ≥ 2/3`) is excluded and case 1 gives `λ = 1/2`, which is already an interior pair. Hence **a naive-tight `Q` with `Min(R) = {c}` must be in case 3**, and the only question there is whether `X = e` (normal form) or `X > e` (the *deep* sub-case).

The deep sub-case cannot occur when `R` is a tower — that is Theorem 3.1, proved in §3.2–3.3.

**Remark 2.4 (average identity and its limits).** For `D = R∖A` and `r ∈ D`, Theorem 1.5 and the fact that positions `0..α(L)−1` all lie in `D` give the exact identity

```
Σ_{r∈D} N(a<r) = 2e|D| + |D|·X − Σ_L α(L)(α(L)+1)/2,
(1/|D|) Σ_{r∈D} λ(a,r) = 1 − Σ_L α(L)(α(L)+1) / (2E|D|).
```

Verified exactly on all 6 378 Case-β pairs with `|P| ≤ 7` (`gapB_casebeta.py`: identity 6 378/6 378) and on all 557 Case-β pairs over towers with `|P| ≤ 9` (0 failures). Since `α ≤ |D|`, one gets the lower bound `(1/|D|)Σ_{r∈D} λ(a,r) ≥ (3+ᾱ)/(4+2ᾱ) ≥ 1/2`, where `ᾱ = X/e`; but the average alone does *not* force an interior pair — over tower pairs it takes values as large as `6/7` — so the prefix-spread argument of §3.3 is genuinely needed. (At `c` itself the value is `λ(a,c) = 2e/E ≤ 1/3`.)

---

## 3. The Tower Theorem (the two-minima normal form when `R` is a tower)

**Theorem 3.1 (Tower Theorem).** Let `R` be an ordinal sum of blocks `•` and `V₃`, and let `A, B` be up-sets of `R` with `A ∪ B = R`. Let `Q = {a,b} ∪ R` with `a < A`, `b < B`, `a ⊥ b` (so `Min(Q) = {a,b}`). If `Q` is naive-tight, then `R` has a unique minimum `c` and

```
{A, B} = { R∖{c}, R },
```

i.e. `Q = V₃ ⊕ (R−c)`.

The proof has three ingredients.

### 3.1 First-block table

Write `R = T_1 ⊕ ⋯ ⊕ T_k` with `T_i ∈ {•, V₃}`, and let `A_1 = A∩T_1`, `B_1 = B∩T_1`. If both are non-empty then `α(L), β(L)` are decided inside `T_1`, so `λ(a,b) = (1+Ŷ)/(2+X̂+Ŷ)` with `X̂, Ŷ` the averages of `α, β` over the `e(T_1)` block extensions — independent of the later blocks. The exact table (computed by `gapB_towerproof.py`):

| `T_1` | `A_1` | `B_1` | `X̂` | `Ŷ` | `λ(a,b)` | verdict |
|---|---|---|---|---|---|---|
| `•` | `{c}` | `{c}` | 0 | 0 | 1/2 | interior |
| `V₃` (x isolated, y<z) | `{x}` | `{y,z}` | 1 | 1/3 | 2/5 | interior |
| `V₃` | `{x}` | `V₃` | 1 | 0 | 1/3 | case 3 of Thm 2.1 |
| `V₃` | `{z}` | `V₃` | 5/3 | 0 | 3/11 | case 3 of Thm 2.1 |
| `V₃` | `{x,z}` | `{y,z}` | 2/3 | 1/3 | 4/9 | interior |
| `V₃` | `{x,z}` | `V₃` | 2/3 | 0 | 3/8 | case 3 |
| `V₃` | `{y,z}` | `{x}` | 1/3 | 1 | 3/5 | interior |
| `V₃` | `{y,z}` | `{x,z}` | 1/3 | 2/3 | 5/9 | interior |
| `V₃` | `{y,z}` | `V₃` | 1/3 | 0 | 3/7 | case 3 |
| `V₃` | `V₃` | `{x}` | 0 | 1 | 2/3 | `≥ 2/3`, excluded by orientation |
| `V₃` | `V₃` | `{z}` | 0 | 5/3 | 8/11 | `≥ 2/3` |
| `V₃` | `V₃` | `{x,z}` | 0 | 2/3 | 5/8 | interior |
| `V₃` | `V₃` | `{y,z}` | 0 | 1/3 | 4/7 | interior |
| `V₃` | `V₃` | `V₃` | 0 | 0 | 1/2 | interior |

(The remaining `(A_1,B_1)` pairs have `A_1 = ∅` or `B_1 = ∅`:)
* `A_1 = ∅` forces `B_1 = T_1`, hence `B = R` (an up-set containing block 1 contains every later block and all of `T_1`) — **case 3 of Theorem 2.1**.
* `B_1 = ∅` and `A_1 = T_1` give `α = 0` and `β ≥ |T_1|`, so `λ(a,b) = (e+Y)/(2e+Y) ≥ 2/3` (`≥ 4/5` when `T_1 = V₃`): excluded by the orientation `λ(a,b) ≤ 1/2`.

Hence, in the orientation `λ(a,b) ≤ 1/2`, every configuration with `T_1 = •` or `T_1 = V₃` is either already interior or falls in **case 3 with `B = R`**. (If `T_1 = •` and `c ∈ A∖B`, case 2 applies: `λ ≥ 2/3`.)

### 3.2 The Case-β formula

It remains to treat case 3: `B = R` (so `β(L) = 0` and `Y = 0`), `A` an up-set with `c ∉ A`, `R` a tower. If `A = ∅`, Proposition 8 of the tower memo (position spread) gives an interior pair among the `λ(a,r)` for `m ≥ 2`, and `m = 1` is `V₃` itself. So assume `A ≠ ∅`, and let

```
j  = the first block meeting A,
O_j = |T_1| + ⋯ + |T_{j−1}|     (number of elements before block j),
D_j = T_j ∖ A,
ρ  = (1/e(T_j)) · Σ_{extensions of T_j} (length of the initial run of D_j-elements).
```

Because `D = R∖A` is a down-set and `A` starts in block `j`, the first `A`-element lies in block `j` and

```
α(L) = O_j + (initial run of D_j in the T_j-part of L)   for every L;
```

therefore `X/e = O_j + ρ` and, by Theorem 1.4,

```
λ(a,b) = 1 / (2 + O_j + ρ).                                            (3.1)
```

The possible values of `ρ` are exactly (enumerating the up-sets of a block):

```
T_j = •   : ρ = 0
T_j = V₃  : ρ ∈ { 0, 1/3, 2/3, 5/3 }        (D_j = ∅, {x}, {y}, {x,y}).
```

**Consequence.** `λ(a,b) = 1/3` iff `O_j + ρ = 1` iff `(O_j, ρ) = (1, 0)`: the first block is a single point `c`, and `D = {c}`, i.e. `A = R∖{c}` — the normal form. If `O_j + ρ > 1` then `λ(a,b) < 1/3` and an interior pair must be found.

### 3.3 Prefix spread

Let `w ∈ T_1 ⊕ ⋯ ⊕ T_{j−1}` (a "prefix" element). Since its position satisfies `j_w ≤ O_j − 1 < O_j ≤ α(L)`, Theorem 1.5 gives `min(α,j_w) = j_w`, hence

```
λ(a, w) = ( 2e + Σ_L j_w(L) ) / E = (2 + q_w) / (2 + O_j + ρ),          (3.2)
```

where `q_w` is the average position of `w` over `LE(R)`. By the argument of Proposition 8 (tower memo), the multiset `{q_w}` of a tower has consecutive gaps at most `4/3`, minimum `0` or `1/3`, maximum `O_j − 1`. Hence `S = {2+q_w}` lies in `[2, O_j+1]` with gaps `≤ 4/3`.

Put `D0 = 2 + O_j + ρ` and `I = (D0/3, 2D0/3)`, an interval of length `D0/3`. If `O_j ≥ 5`:

```
D0 ≥ 7,   so  D0/3 > 2  and  2D0/3 < O_j + 1,   and  |I| = D0/3 ≥ 7/3 > 4/3,
```

so `I ⊂ (2, O_j+1)` has length exceeding the maximal gap of `S`; therefore `S ∩ I ≠ ∅` and some prefix element has `λ(a,w) ∈ (1/3,2/3)`. The finitely many remaining values `O_j ∈ {2,3,4}` are checked exhaustively over all compositions into blocks `1` and `3` and all four values of `ρ` (`gapB_towerproof.py`, part B): **no exception**. For `O_j = 1` the single prefix element has `q = 0` and `λ = 2/(3+ρ)`, interior for `ρ > 0` and `= 2/3` for `ρ = 0`; for `O_j = 0` the cut block is `T_1`, and the block analysis of §3.1 applies (`D_1 = {x,y}` gives `p = 3/11` but the pair `(x,y)` sits at `λ_Q(x,y) = 4/11`, interior). ∎

### 3.4 Machine verification of the Tower Theorem

`gapB_tower.py` enumerates **all** towers `R` with `|R| ≤ 14` (compositions into `1` and `3`; 106 s of CPU), all pairs of up-sets `A,B` with `A ∪ B = R`, builds `Q`, and classifies by exact subset DP:

```
pairs total 14028,  naive-tight 552,  normal form 552,  F1 failures 0,  F2 failures 0
naive-tight pairs by m=|R|:  1→2, 2→2, 3→2, 4→4, 5→6, 6→8, 7→12, 8→18, 9→26,
                            10→38, 11→56, 12→82, 13→120, 14→176
naive-tight pairs with |Min(R)| ≥ 2:  0
```

The factor 2 is the two namings of `(a,b)`; the 276 normal-form classes are exactly the tight towers with two minima at `n = m+2 ∈ {3,…,16}` (1,1,1,2,3,4,6,9,13,19,28,41,60,88, summing to 276 = A000930 through `n = 16`), matching the tight faces of the tower memo through `n = 13` and the published counts through `n = 14`. F1/F2 are the exact formula checks `E = 2e+X+Y`, `λ(a,b) = (e+Y)/E` and (3.1): zero failures. This takes the machine check of the Tower Theorem two orders beyond the published census (`n ≤ 14`).

---

## 4. Reduction: Gap B follows from Lemma I

**Lemma I (interior-pair inheritance).** *Let `Q` be a finite poset with exactly two minimal elements `a,b`, and `R = Q∖{a,b}`. If `R` has a pair `x,y` with `1/3 < λ_R(x,y) < 2/3`, then `Q` has a pair `u,v` with `1/3 < λ_Q(u,v) < 2/3`. Equivalently: if `Q` satisfies the rig test's condition (ii), then so does `R`.*

**Theorem 4.1.** Assume Lemma I. Then every naive-tight poset with exactly two minima is a tower; more precisely `Q = V₃ ⊕ (R−c)`.

*Proof.* Strong induction on `n = |Q|`, the induction hypothesis being "every naive-tight poset of order `< n` is a tower". Let `Q` be naive-tight with minima `a,b`. By Lemma I, `R = Q∖{a,b}` is naive-tight; `|R| = n−2`, so by induction `R` is a tower. Lemmas 1.1 and 1.6 give the two up-sets `A,B` with `A∪B = R`. The Tower Theorem (3.1) then gives `{A,B} = {R,R∖{c}}`, i.e. `Q = V₃⊕(R−c)`, a tower. ∎

So **Gap B is now equivalent to Lemma I**: the entire "tower-structure" content of Gap B is proved, and the only missing statement is a general fact about pair probabilities under deleting the two minima.

**Remark 4.2 (the equivalence is honest).** Conversely, Gap B implies Lemma I: if every naive-tight poset with exactly two minima is a tower, then for such a `Q` we have `Q = V₃⊕Q'`, hence `R = •⊕Q'` is a tower and therefore naive-tight. So

```
Gap B  ⟺  Lemma I        (Theorem 3.1 being proved outright).
```

The reduction is not circular in the logical sense — Theorem 3.1 is a theorem about towers that is proved without any induction hypothesis — but it does say that Lemma I is exactly as hard as Gap B itself. What the reduction buys is a clean separation: the tower-structural part of Gap B is now a theorem, and the remaining statement `B-I` mentions no towers at all. It is a statement about the tilt `max(α,β)+2` that the two-minima deletion applies to `LE(R)`.

---

## 5. Lemma I: status, evidence, and why it is not formal

**Direct verification.** `gapB_inherit.py` scans every poset of order `3..9` with exactly two minima (68 119 posets), classifies `Q` and `R` by exact subset DP, and checks the implication `R interior ⇒ Q interior`:

```
total |Min(Q)|=2 posets n≤9 : 68119
with R having an interior pair : 67891
counterexamples                : 0
```

**Why it is not a formal consequence of monotonicity.** The balance constant is *not* monotone under deleting a minimal element: `V₃` has `b = 1/3`, and deleting a chain element of `V₃` leaves a 2-antichain with `b = 1/2` (while deleting the isolated point leaves a 2-chain with `b = 0`). `gapB_mono.py` finds at least 10 minimal-deletion violations at `n ≤ 8` (the witness list is capped at 10), the first being `V₃` itself. So Lemma I genuinely needs *two* deletions and the covering hypothesis `A∪B = R`.

**Supporting classification (one-step wash-out).** `gapB_onestep.py` classifies every pair `(P,A)` with `|P| ≤ 7` where `P` has an interior pair and `Q = P` plus one new minimal element below the up-set `A` is naive-tight. There are 24 such wash-outs, and **every one has `Q` a tower** (a `V₃ ⊕ …`); in particular, whenever the one-step extension is naive-tight but not a tower, `P` is already naive-tight. This is the structural reason Lemma I is plausible: wash-outs only happen inside the tower family.

**Why no counterexample can exist below n = 15.** By the published census (arXiv:2607.23926, and the shop census to n = 13), every naive-tight poset of order `≤ 14` is a tower; deleting the two minima of a tower with exactly two minima leaves a tower, hence a naive-tight poset. So Lemma I holds for `n ≤ 14` *conditionally on the census* (and unconditionally for `n ≤ 9` by the scan above). A counterexample, if any, must have at least 15 elements.

**The exact gap.** Lemma I is not implied by any statement proved in this memo: Theorems 1.4–1.5 express `λ_Q(x,y)` for `x,y ∈ R` as the *tilted* average

```
λ_Q(x,y) = [ 2e·λ_R(x,y) + Σ_L max(α_L,β_L)·1[x<y in L] ] / (2e + X + Y),
```

and the tilt can genuinely push a pair out of the band: the smallest example is `n = 6`, rows `[60,36,0,32,4,0]`, where a pair with `λ_R = 3/8` has `λ_Q = 7/22 < 1/3`. In that example another pair of `Q` is interior, which is precisely what Lemma I asserts in general.

---

## 6. Machine checks and faces

### 6.1 Faces table (every number computed in code; `gapB_faces.py`)

| n | source | posets | `\|Min\|=2` | naive-tight `\|Min\|=2` | normal form |
|---:|---|---:|---:|---:|---:|
| 3 | exhaustive `lvl3.bin` | 5 | 2 | 1 | 1 |
| 4 | exhaustive | 16 | 7 | 1 | 1 |
| 5 | exhaustive | 63 | 27 | 1 | 1 |
| 6 | exhaustive | 318 | 134 | 2 | 2 |
| 7 | exhaustive | 2 045 | 814 | 3 | 3 |
| 8 | exhaustive | 16 999 | 6 258 | 4 | 4 |
| 9 | exhaustive | 183 231 | 60 877 | 6 | 6 |
| 10 | core witnesses (`core9-witness.bin`) | 27 tight | 9 | 9 | 9 |
| 11 | core witnesses (`core10-witness.bin`) | 40 tight | 13 | 13 | 13 |
| 13 | core witnesses (`wit87.bin`) | 87 tight | 28 | 28 | 28 |

All `n ≤ 9` naive-tight two-minima posets have `|Min(R)| = 1`, with `Min(R) = {c} ⊆ B∖A` and `λ(a,b) = 1/3` exactly (case 3 of Theorem 2.1 with `X = e`); the counts by `n` are `1,1,1,2,3,4,6` and agree with the tight towers with two minima (`A000930(n−3)`). Core faces: `|Min| = 1/2` splits `18/9` at n=10, `27/13` at n=11, `59/28` at n=13, all towers, `e = 3^v`, all two-minima members in normal form.

### 6.2 Formula validation

`gapB_formulas.py` (part 1) checks, for **all 7 242 posets with `|Min| = 2` at `n ≤ 8`**, that `E = 2e+X+Y`, that the first-slot counts are `e+Y` and `e+X`, that `min(α,β) = 0` everywhere, and the pair formula of Theorem 1.5: **0 failures**. `gapB_tower.py` checks the same identities and the Case-β formula (3.1) on all 14 028 tower pairs: **0 failures**.

### 6.3 Scripts and transcripts (all in the work dir)

```
gapB_scan.py        exhaustive n=3..9 |Min|=2 anatomy + normal form   -> gapB-scan.json
gapB_probe.py       case statistics (A∩B, A∖B, B∖A)                    -> gapB-probe.json
gapB_inherit.py     Lemma-I scan (Q,R) n<=9                            (38.7 s)
gapB_mono.py        one-element deletion monotonicity counterexamples  (22.8 s)
gapB_onestep.py     one-step wash-out classification |P|<=7            (13.2 s)
gapB_casebeta.py    Case-beta reduction on ALL P with unique min, m<=7 (6378 pairs, 18/18)
gapB_core.py        n=10,11,13 witness decode + normal form            -> gapB-core.json
gapB_tower.py       Tower Theorem, all towers |R|<=14 (n<=16)          -> gapB-tower-faces.json
gapB_towerproof.py  first-block table + prefix-spread finite check
gapB_avg.py         average identity + range over Case-beta tower pairs
gapB_faces.py       faces table                                        -> faces-gapB-1206.json
```

Reference runtimes (machine `time`, same box): `gapB_tower.py 14` 1 m 45.7 s; `gapB_core.py` 0.48 s; `gapB_casebeta.py` (m≤7) 3.8 s; `gapB_inherit.py` (n≤9) 38.7 s; `gapB_mono.py` (n≤8) 22.8 s; `gapB_scan.py 9` 29.7 s.

---

## 7. The remaining sub-gap, exactly

> **Sub-gap B-I (interior-pair inheritance).** Let `Q` be a finite poset with exactly two minimal elements `a, b`, and put `R = Q∖{a,b}`. Then: if `R` has a pair `x, y` with `1/3 < λ_R(x,y) < 2/3`, then `Q` has a pair `u, v` with `1/3 < λ_Q(u,v) < 2/3`. Equivalently, if `Q` has no pair strictly inside `(1/3, 2/3)`, neither does `R`.

**Status.** Open in general. Verified for all `|Q| ≤ 9` (67 891 instances with `R` non-naive, 0 exceptions). No counterexample exists for `|Q| ≤ 14` given the published census. It is *not* a consequence of one-element monotonicity of the balance constant (false: `V₃` has `b = 1/3` and deleting a chain element gives `b = 1/2`), and the tilt formula shows why: deleting the two minima reweights `LE(R)` by `max(α,β)+2`, which can move a pair's probability across the boundary `1/3` (smallest instance: `n=6`, rows `[60,36,0,32,4,0]`, `3/8 ↦ 7/22`).

If Lemma I is granted, Theorem 4.1 gives the full two-minima normal form for all `n`, and the tower theorem's two-minima case is closed.

---

## 8. Lean-landability

**Does the normal form, once proved, close Theorem B's two-minima case?** Yes, and in the sharpest form: the two-minima case of Theorem B is exactly statement (N), and by Theorem 4.1 statement (N) is equivalent to Lemma I + the Tower Theorem. The Tower Theorem is now proved, so in Lean the two-minima case reduces to formalising

* the insertion bijection `LE(Q) ≃ ⨆_{L ∈ LE(R)} {g_a ≤ α(L)} × {g_b ≤ β(L)} / (g_a = g_b ⇒ 2 orders)` and its cardinality corollary `E = 2e+X+Y` (Theorem 1.4),
* the Tower Theorem's first-block table and the prefix-spread argument (finite case bash on `List Block`, plus the arithmetic of §3.3),
* **and Lemma I**, which is the only non-finite ingredient.

Lean-ready now, sorry-free: Lemmas 1.1–1.6, Theorems 1.4–1.5 (finite insertions, `Finset` cardinalities), Theorem 2.1 + Corollaries 2.2–2.3 (case bash), the Tower Theorem's first-block table and the `O_j ∈ {2,3,4}` finite check (decidable arithmetic), and Proposition 8 reused from the tower memo. The honest PR states Theorem A (`tower_tight`), the equivalence `tight ↔ tower` as a conjecture with the computational certificate through `n = 13` (literature `n = 14`), and — new here — the *conditional theorem*: `Lemma I → two-minima normal form`, with Lemma I as the single `sorry`.

---

## 9. Ledger of claims

| # | claim | status |
|---|---|---|
| 1 | `A∪B = R`; `a⊥r ⇒ b<r`; `b⊥r ⇒ a<r` | **PROVED** (1.1, 1.6) |
| 2 | fiber lemma `N_L = (α+1)(β+1)+min(α,β)+1`, `min(α,β)=0` | **PROVED** (1.2, 1.3) |
| 3 | `E = 2e+X+Y`, first slots `e+Y`, `e+X`, `λ(a,b) = (e+Y)/E` | **PROVED** (1.4) |
| 4 | pair formula `N(a<r) = e + Σ(min(α,j_r)+1)(β+1)` | **PROVED** (1.5) |
| 5 | singleton trichotomy with exact `λ` values | **PROVED** (2.1) |
| 6 | `λ=1/3 ⟺ X=e ⟺ A=R∖{c} ⟺ Q=V₃⊕(R−c)` in case 3 | **PROVED** (2.2) |
| 7 | orientation: only case 3 survives, cases 1/2 give interior/excluded values | **PROVED** (2.3) |
| 8 | Tower Theorem `{A,B} = {R, R∖{c}}` for towers `R`, all `n` | **PROVED** (§3), machine-checked 14 028 pairs (`n ≤ 16`) |
| 9 | Gap B ⟸ Lemma I | **PROVED** (4.1) |
| 10 | Lemma I (interior-pair inheritance) | **OPEN** — verified n ≤ 9, no counterexample < 15 |
| 10b | average identity `(1/\|D\|)Σ_{r∈D} λ(a,r) = 1 − Σα(α+1)/(2E\|D\|)`, lower bound `≥1/2` | **PROVED** + verified 6 378/6 378 and 557/557 |
| 11 | normal form on every tight two-minima poset at `n ≤ 11` (and 28 at `n = 13`) | **VERIFIED** |
| 12 | `b(Q)` attained at a minimal-anchored pair | **FALSE** (1 161 counterexamples at `n ≤ 7`; `gapB_inherit2.py`) |
| 13 | one-element deletion monotonicity of `b` | **FALSE** (first counterexample: `V₃`) |

---

## 10. Reproduction

```bash
cd C:/Users/user/shop4/data/tower-lemma-1206
python gapB_scan.py 9          # exhaustive n<=9, |Min|=2, normal form (29.5 s)
python gapB_inherit.py 9       # Lemma I scan (38.7 s)
python gapB_formulas.py        # exact-formula validation (part 1; part 2 superseded by gapB_tower.py)
python gapB_core.py            # n=10,11,13 core witnesses + normal form
python gapB_tower.py 14        # Tower Theorem census |R|<=14 (n<=16, 106 s)
python gapB_towerproof.py      # first-block table + prefix-spread finite check
python gapB_casebeta.py 7      # Case-beta reduction, all P with unique min, |P|<=7
python gapB_onestep.py 7       # one-step wash-out classification
python gapB_faces.py           # faces table -> faces-gapB-1206.json
```

Gates: `lvl{n}.bin` has `A000112(n)` records; the core witness files decode to 27 / 40 / 87 tight records at n = 10/11/13; the tower-pair census reproduces `2·A000930(m+2−3)` naive-tight members.
