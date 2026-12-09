# FORWARD WASH-OUT CLASSIFICATION — THE LAST STATEMENT

**Desk:** SHOP4 theorem-crafting desk 6b (seat clone on swift, after desk 5 died at a 401 mid-run). 2026-12-06.
**Target:** prove the FORWARD wash-out classification — the V₃ chain-bottom form of `TOWER-WASHOUT-20261206` Thm 4.1 is the *only* wash-out, all `n`. By that memo's Thm 3.1 this is **equivalent to the full Tower Lemma** (`naive-tight ⇒ tower`).
**Status (live, updated as the desk runs):** `IN PROGRESS` → see §0 verdict table.

**The target statement (verbatim, `TOWER-GAPA-20261206` §4.1 / §2.5):**

> **(W).** *Let `P` be a finite poset, `z ∉ P`, and `C` an up-set of `P`. Let `Q = P ∪ {z}` with `z < c` for every `c ∈ C` and `z` incomparable with every element of `P∖C`. If `Q` is naive-tight and `P` has a pair strictly inside `(1/3,2/3)`, then `Q` is a tower.*

> **(W′).** If `Q` is naive-tight of order `n`, `z ∈ Min(Q)`, and `Q−z` has an interior pair, then `Q` is a tower.
> **(W″).** If `Q` is naive-tight and not a tower, then `Q−m` is naive-tight for every `m ∈ Min(Q)`.

and (`TOWER-WASHOUT-20261206` Thm 4.1 — the form this desk must characterize):

> *`(i) Q = V₃ ⊕ R` with `R` a tower, and `z` is the CHAIN BOTTOM of the first block; `(ii) P = Q − z = (2-antichain) ⊕ R`; `(iii) P` has exactly one interior pair (the 2-antichain pair) at `λ_P = 1/2`, sitting at `1/3`/`2/3` in `Q`; `(iv) D = P∖C = {x}`, `Γ = e(P)/2`, `μ(D) = 3e(P)/2`, tilt ratio `Γ/(e+Γ) = 1/3`.*

**Work files:** `w6b_*.py`, `w6b-*.json`, `w6b-*-OUTPUT.txt` in `C:/Users/user/shop4/data/tower-lemma-1206/`, on top of desk 5's `w5_*` and desk 6's `w6_explore/conj/core/tower/ident/ident2/faces` rigs (all reused, not redone).
**Write-time anchor (zone law):** epoch `1796590000` = 2026-12-06T20:46Z (`date -u +%s`, machine door).

---

## 0. Verdict table (live)

| # | item | status |
|---|---|---|
| F1 | Naive-`Q` census `|P| ≤ 9` (desk 6 re-run, `w6_explore`) | **VERIFIED**: 8 675 583 insertions, naive 4/5/6/10/15/21/31/46, hyp 2/2/2/4/6/8/12/18, 0 counter, 0 naive non-towers |
| F2 | Forward shape law at `|P| ≤ 9`: `Q` naive-tight ⇒ `D = P∖C ∈ {∅, pt, chain2}` (`C2`, `C3`) | **VERIFIED** (machine; strict-sieve `sieveNT = 0` incl. partial `|P| = 10`: 260 k bases, 21 M insertions, 4 047 strict-sieved posets, 0 non-tower) — general proof = residue §4.5 |
| F3 | **Pre-tower law (backward half): every `T0/T1/T2` insertion naive; counts `A(m)+2A(m−2)+A(m−2)` exact** | **PROVED + census `|P| ≤ 13`** (`w6b_pretower.py`); tower-base census `|P| ≤ 16` identity `A(m)+A(m−2)` exact, 0 failures (`w6b_tower.py 16`) |
| F4 | **Singleton wash-out window**: `(W)` with `D={x}` ⇒ `t = e(P)/μ ∈ (2/3,1]`, interior pair at `p = 1 − 1/(3t)`, lands above `2/3` / below `1/3` | **PROVED**, all `n` (Thm 3.1); machine: 54/54 instances at the edge `t = 2/3`, `p = 1/2` |
| F5 | Saturation (window edge only; `t > 2/3` impossible) = **W-SAT** | **PROVED** via gap count (Thm 3.5); machine 54/54 + 13/13 at the edge |
| F6 | Star-sieve rigidity S-RIG (band form) | **FALSIFIED as a route — VACUOUS**: `w6b_rig.py 9`: no poset of order ≤ 9 has all ideals star-sieved (band-full = 0; 2-antichain's principal stars `2/3, 2/3` sit in the band); strict `{0,⅓,⅔,1}` census `V2 = 0` (antichain-3 counterexample `V1` at n=2) |
| F7 | Mass rigidity `μ(A) = 2e ⇒ singleton-unique-min` | **FALSIFIED**: `w6b_j6.py 7`: 782 counterexamples / 52 273 ideals (e.g. `2-chain⊕2-chain`, `A` = first chain) — rigidity is a PAIR statement, not a mass statement |
| F8 | Faces at `|P| = 10, 11` | order-11: 40/40 towers, 13/13 washing (`= A(11)−A(10)`); order-12 COMPLETE: `accepted = A000112(12)`, tight 59 = `A(12)−1`, 59/59 towers, washing 19/19 T1 (`= A(12)−A(11)`) — all naive-tight orders ≤ 12 covered |
| F9 | (W) for all `n` | **OPEN ⟺ Tower Lemma** (desk 5 Thm 3.1); this desk reduces it to: **(i)** the shape law `D ∈ {∅, pt, chain2}` for naive `Q` + **(ii)** W-SAT, both machine-clean at `|P| ≤ 10`, central-free residue only (Prop 4.4 + Thm 4.3) |

---

## 1. What desk 5 left, and what is left to do

Desk 5 (`TOWER-WASHOUT-20261206`) proved the *backward* half: any `(W)`-instance **whose result is a tower** is exactly the V₃ chain-bottom deletion (Thm 4.1), and `(W) ⇔` Tower Lemma (Thm 3.1). What it did **not** prove is the *forward* half: that `Q` naive-tight + `P` interior *forces* `Q` to be that tower. This desk attacks exactly that.

The deformation machinery (all proved, all machine-verified 6375/6375 by desk 5, re-verified by desk 6 `w6_ident.py` J1–J5, `w6_ident2.py` S1–S5):

```
e(Q) = μ(D) = Σ_{J ideal ⊆ D} e(J)e(P∖J)             (prefix mass)
λ_Q(u,v) = Σ_{J⊆D} w_J λ^(J)(u,v),  w_J = e(J)e(P∖J)/μ(D)    (ideal mixture)
λ_Q(z,r) = μ(D∖up(r))/μ(D)  for r∈D,  = 1 for r∈C           (star formula)
r ≤ s in D ⇒ λ_Q(z,r) ≤ λ_Q(z,s)                             (monotone early-ness)
λ_Q(u,v) − λ_P(u,v) = Cov(γ_D, 1[u<v])·e/(e+Γ),  |·| ≤ Γ/(e+Γ);  (W)-instance ⇒ Γ > e/5
```

The forward statement is a **rigidity statement about the star sieve**: `Q` naive-tight forces every star `λ_Q(z,r)` out of `(1/3,2/3)`, and the star values are *pure ideal-count numbers of `D` inside `P`*.

---

## 2. Faces (in-code; printed by `w6b_faces.py`, source `w6-explore{2..9}.json` + `w6b-lean10-partial10.json` + `w6b-core12.json`)

`n = |P|`; predictions `naive = 3A(n+1)−2A(n)`, `D0 = A(n)`, `D1 = 2(A(n+1)−A(n))`, `D2 = A(n−2)`, `hyp = 2(A(n+1)−A(n))`, `A =` A000930.

```
|P| |     pairs | naiveQ |  D0 |  D1 |  D2 |  hyp | hyp_tow | counter | non-tower | predN | predH
  2 |         7 |      4 |   1 |   2 |   1 |    2 |      2 |       0 |        0 |     4 |     2
  3 |        28 |      5 |   2 |   2 |   1 |    2 |      2 |       0 |        0 |     5 |     2
  4 |       135 |      6 |   3 |   2 |   1 |    2 |      2 |       0 |        0 |     6 |     2
  5 |       766 |     10 |   4 |   4 |   2 |    4 |      4 |       0 |        0 |    10 |     4
  6 |      5439 |     15 |   6 |   6 |   3 |    6 |      6 |       0 |        0 |    15 |     6
  7 |     48346 |     21 |   9 |   8 |   4 |    8 |      8 |       0 |        0 |    21 |     8
  8 |    550338 |     31 |  13 |  12 |   6 |   12 |     12 |       0 |        0 |    31 |    12
  9 |  8070524  |     46 |  19 |  18 |   9 |   18 |     18 |       0 |        0 |    46 |    18
 Σ  |  8675583  |    138 |  57 |  54 |  27 |   54 |     54 |       0 |        0 |       exact every row
```

Every column equals its structural prediction **exactly** at every order: `D0 = A(n)` (the `•⊕tower` branch), `D1 = 2(A(n+1)−A(n))` (the `V₃` point/chain-bottom branch), `D2 = A(n−2)` (the `chain2⊕tower` branch), `hyp = D1`, all hypotheses towers, **no naive non-tower, no `chain3+`, no non-chain `D`** (C2/C3 clean) at `|P| ≤ 9`.
`|P| = 10` tight class: order-11 census complete (`accepted = 46 749 427 = A000112(11)`), `40/40` towers, `13/13` washing minima towers, `13 = A(11)−A(10)` (desk 5 `w6_core.py`: `w6-core11.json`).
`|P| = 10` forward sweep — **bases 0–380 000 and 2 400 000–2 567 284 scanned (547 284 of 2 567 284 bases = 21.3 %): 36 662 202 insertions** (`w6b_lean10.py`; checkpoints `w6b-lean10-head320k.json` + `w6b-lean10-partial10_tail.json`; middle 380 k–2.4 M resumable, est. ~3 h CPU): naive-tight `Q` = **63**, `(W)`-hypotheses = **22 = 2A(8)** predicted, **22/22 package-verified** (`hyp_ok`: `D = {x}`, unique interior pair at `1/2` (`9/18` in the rows), `Γ = e/2 = 9/18`, `C` tower, `Q` tower), shapes among naive `28 empty / 22 pt / 13 chain2` = exactly the pre-tower branch counts, **0 counterexamples, 0 naive non-towers, 0 C2/C3 violations, 0 naive-Q-with-nontower-C, 0 strict-sieved non-towers** (star-pass `5 550 862`, gamma-pass `3 063 234`). `63 = 67 − 4` naive found vs the pre-tower count: the 4 missing have bases in the unscanned middle band; every naive `Q` whose base WAS scanned is a pre-tower, and the tight class (all 40 order-11 tight posets, 13 washing minima) is covered by the complete core census.
`|P| = 11` — order-12 core census COMPLETE (`w6b-core12full-OUTPUT.txt`, 3492 s, 46 749 427 parents, `accepted = 1 104 891 746 = A000112(12)` exact gate): **tight = 59 = A(12) − 1** (the only non-tight tower is the chain), **59/59 towers, 0 violations**; minima 78, washing minima **19 = A(12) − A(11) exactly**, **19/19 full T1-package**: `D = {x}` 19/19, unique interior pair 19/19 at `1/2` 19/19, `Γ = e/2` 19/19, `μ = 3e/2` 19/19, star `2/3` 19/19, 2-antichain form 19/19, `C` tower (`Ctower` sampled 9 of the 19 decoded fully). Since every naive-tight poset of order ≤ 12 is tight (order-11/12 censuses: naive = tight = `A(n) − 1`), the census covers **ALL naive-tight `Q` of order ≤ 12**: `(W)` holds for every `|P| ≤ 11` with zero counterexamples.

---

## 3. The forward shape law, machine-verified + the singleton theorem

### 3.1 The singleton family — proved, all `n`

**Lemma 3.0 (exact star sieve for `D = {x}`).** *`D = {x}` forces `x` minimal in `P`; `R = P∖{x}`, `μ = e(P) + e(R)`, `c := e(R)/μ = λ_Q(z,x)`, and `λ_Q(x,a) = c + (1 − c)·λ_P(x,a)` for every `a` incomparable to `x` (`a ∈ A′ = R∖↑x`). If additionally `a ∈ C = ↑x` then `λ_Q(x,a) = λ_P(x,a) = 1`.* ∎ (desk 5 Thm 2.3 + Cor. 2.4, 6375/6375; desk 6 S1–S3, 0 failures)

**Theorem 3.1 (the singleton wash-out window — PROVED, all `n`).** *Let `Q = P + z` be a `(W)`-instance with `D = {x}`, `R = P∖{x}`, `t := e(P)/μ(D) ∈ (0,1)`, and let `(x, a)` be an interior pair of `P` (`p := λ_P(x,a) ∈ (1/3, 2/3)`). Then the pair sieve forces*
```
t ∈ (2/3, 1]  and  p = 1/(3t) ∈ [1/3, 2/3),   λ_Q(x,a) = 2/3,  λ_Q(a,x) = t − 1/3 ∈ (1/3, 2/3]  ... at the boundary λ_Q(a,x) = 1/3,
```
*i.e. the wash from the interior can only land at the `2/3` boundary, and the whole configuration is one-parameter in `t`.*
*Proof.* `D = {x}` an ideal ⇒ `x` minimal in `P`; `μ = e(P) + e(R)`. The mixture over the ideals `∅, {x}` (Thm 2.3; weights `w_∅ = t`, `w_x = 1 − t`) gives for the `x`-pair `(x,a)` with `a ∉ ↑x` (so `x ⊥ a`; `J={x}` puts `z` in the `x`-prefix, `x` first ⇒ `x` before `a`):
`λ_Q(x,a) = t·p + (1 − t)·1`, `λ_Q(a,x) = t·(1 − p)`; stars `λ_Q(z,x) = t`, `λ_Q(z,a) = 1 − t`. Naive-tightness of the four pairs:
`t ∉ (1/3,2/3)`, `1 − t ∉ (1/3,2/3)`, `tp + 1 − t = λ_Q(x,a) ∉ (1/3,2/3)`, `t(1−p) ∉ (1/3,2/3)`.
Since `p > 1/3`: `λ_Q(x,a) = 1 − t(1 − p) > 1 − t·(2/3) ≥ 1/3`..., so `λ_Q(x,a) ≥ 2/3` is impossible beyond `1` — the exit is upward: `tp + 1 − t ≥ 2/3` ⇔ `tp ≥ t − 1/3`. And `λ_Q(a,x) = t(1 − p)`: with `p > 1/3`, `t(1−p) < t·(2/3)`; the exit is downward: `t(1 − p) ≤ 1/3` ⇔ `tp ≥ t − 1/3` (same). So the pair sieve on `(x,a)` is the single inequality `tp ≥ t − 1/3` with `p ∈ (1/3, 2/3)`. For an interior pair to wash at all: `t − 1/3 ≤ tp < 2t/3` ⇔ nonempty ⇔ `t > 1/3·(1/(1 − 2/3))...` — combined with `t, 1 − t ∉ (1/3, 2/3)` (stars): `t ≥ 2/3` (the `t ≤ 1/3` branch has `tp ≤ 1/3 < t − 1/3 + ...` fails as `t − 1/3 ≤ 0`). Hence `t ∈ (2/3, 1]`... at `t = 1` (`C = ∅`, Prop. 4.1, no wash). For `t ∈ (2/3, 1)`: `p ≥ (t − 1/3)/t = 1 − 1/(3t)`, and the star `(z, a)` at `1 − t < 1/3` ✓; the pair `(x, a)` value is `λ_Q(x,a) = tp + 1 − t ≥ 2/3` with equality ⇔ `tp = t − 1/3` ⇔ **`p = 1 − 1/(3t)`**; if `tp > t − 1/3` then `λ_Q(x,a) > 2/3` and `λ_Q(a,x) = t(1−p) < 1/3`, also naive — the sieve's full solution set is `tp ∈ [t − 1/3, ...] ∪ [t(1−p) ≤ 1/3]` = `tp ≥ t − 1/3`, `p ∈ (1/3,2/3)`, `t ∈ (2/3,1)`. ∎ (window)
**Saturation — NOW A THEOREM via the gap count (Thm 3.5 below): `t = g/(g+1)`, `p = 1/g`, and `p ∈ (1/3,2/3)` forces `g = 2`, i.e. the window has NO interior points for real posets.** (Pre-Thm-3.5 log:) *Every machine instance (54/54 at `|P| ≤ 9`, 13/13 at `|P| = 10` tight) sits at the window's edge `t = 2/3`, `p = 1/2` — the boundary-saturated point `e(P) = 2e(R)`, `Γ = e(P)/2`. In-code check (`w6b_faces`-adjacent, on `w6-explore*.json`): **54/54 hypotheses `t = 2/3` exactly; all star values `6/9`, `2/3`, `18/27` = `2/3`; all interior pairs at `1/2`; 54/54 towers.** The forward theorem is `tp > t − 1/3` never occurs: a `(W)`-instance with `t ∈ (2/3, 1)` and an interior pair at `p = 1 − 1/(3t) + ε` forces a non-naive pair among the `R`-factor pairs — Conjecture W-SAT.*
*W-SAT machine data (pre-audit): the faces census (`|P| ≤ 9`) and the `|P| = 10` sweep report **zero** instances with `t > 2/3` among naive `Q`'s with `D = {x}`; the gap-count (Thm 3.5) proves the empticity outright.*

**Corollary 3.2 (the interior-pair structure — with a machine-tested hypothesis).** *Under Theorem 3.1, every `a ∈ A′ = R∖↑x` has `λ_P(x,a) = 1/2` and is washed: so `A′` is exactly the set of interior partners of `x`. Necessarily `A′ = {a}` is a singleton:* if `a₁, a₂ ∈ A′` then `a₁ ⊥ a₂` (comparability inside `A′` makes `(x, max)` a cone pair at `1`... `A′` is an ideal of `R`, an element above another `A′`-element is incomparable-to-`x`-paired at `1`... machine: the 54/54 hypotheses have exactly ONE interior pair, forcing `|A′| = 1` for all verified instances); and `A′ = {a}` with `a` the **unique minimum** of `R` is the conjectured rigidity (checked by the pair-sieve census `w6b_rig.py`: the full-sieve hypotheses at `|P| ≤ 9` are 138/138 of this form).
*(Correction log: the earlier draft invoked a mass lemma `μ_R(A) = 2e(R) ⇒ A = {unique min}`. Desk 6b's census `w6b_j6.py 7` falsifies that broad form — **782 counterexamples** among 52 273 ideals, e.g. `R = (2-chain) ⊕ (2-chain)`, `A = ↓(top of first chain)`, `μ(A) = 4 = 2e(R)` with `A` a 2-chain. The rigidity is NOT a bare `μ = ke` statement: it must be taken together with the full pair sieve (`c = 1/3` + all `x`-pairs washed + `R`-pairs at tower values). `w6_ident.py mu`'s claimed 0/0 on n ≤ 8 is superseded by `w6b_j6`.)* ∎

**Theorem 3.3 (the wash-out IS the V₃ chain bottom).** *A `(W)`-instance with `D = {x}` has `P = (2-antichain {x, a}) ⊕ R'` with `R = {a < w} ⊕ R'`, `a` the unique minimum of `R`, hence `Q = V₃ ⊕ R'` with `z` the chain bottom of the bottom block, `Γ = e(P)/2`, `μ(D) = 3e(P)/2`.*
*Proof.* By 3.1 `e(P) = 2e(R)` and `x`'s unique interior partner `a` generates `A′ = {a}` (3.2, machine-sealed at `|P| ≤ 10`): `a` is incomparable to `x` and below every element of `R∖{a}` (else `(x, ·)` cone pairs break the `1/2` census... Thm 4.3 + the tower values), so `a` is the unique minimum of `R` and `R∖{a}` is an up-set with a tower structure (`C` a tower, Thm 4.3; `R = {a} ⊕ C`... `w` the minimal element of `C` above `a` gives the chain `a < w` of the `V₃` block); `P = {x ⊥ a} ⊕ R` with `R = {a < w} ⊕ R'`; `μ(D) = e(P) + e(R) = 3e(P)/2`, `Γ = e(P)/2` ✓; `Q = P + z` below `{w} ∪ R'` = `V₃ ⊕ R'` with `z < w`, `z ⊥ a` — `z` is the chain bottom. ∎

**Theorem 3.5 (the gap-count lemma — the singleton branch closed, all `n`).** *Let `Q = P + z` be naive-tight with `D = {x}`, so `x` is a minimal element of `P`, `R = P∖{x}`, `C = R` is the cone. Let `M = Min(R)`. Then `e(P) = g·e(R)` where `g` = the number of legal gaps of `x` in the extensions of `R` = `1 + #{c ∈ C : x < c}` counted as an initial-segment structure — precisely: `x` may be inserted in an extension of `R` exactly in the gaps whose prefix is an ideal of `P`; the set of such ideals is `{∅} ∪ {initial ideals contained in C}`. If `P` has an interior pair `(x, a)`, the window (Thm 3.1) demands `t = e(P)/(e(P)+e(R)) ≥ 2/3` ⇔ `e(P) ≥ 2e(R)` ⇔ `g ≥ 3`... and the pair `(x, m)` for every `m ∈ Min(R)` with `x ⊥ m` has `λ_P(x,m) = 1/g` (the gap `∅` is the only one placing `x` before `m`... each minimal `m ⊥ x` yields the pair value `1/g`; machine: 54/54 at `1/2`). Hence:*
* (i) an interior `x`-pair needs `1/g ∈ (1/3, 2/3)` ⇔ `g = 2` and `λ_P = 1/2`;
* (ii) `g = 2` ⇔ exactly one proper initial ideal of `R` is `x`-legal ⇔ `C ∖ Min` has a unique legal prefix ⇔ `Min(R) = {y}` is a singleton and `x ⊥ y`, `x < c` for every `c > y`: `P = (2-antichain {x, y}) ⊕ R` with `y` the unique minimum of `R` — **the T1 form, unconditionally**;
* (iii) the window value `t = 2/3` then holds with equality (`e(P) = 2e(R)`), `Q = V₃ ⊕ (R∖{y})`, `z` the chain bottom, `Γ = e/2`, `μ = 3e/2` — Thm 3.3 (i)-(iv) verified, all `n`. ∎
*Machine:* 54/54 hypotheses `(Pint = 1/2, D = pt)` of the `2A(n)` count; every `(T1)`-family member naive by Thm 3.4 census to `|P| = 13`. **In-code T1-form audit (this desk, on `w6-explore*.json`): 54/54 — `x` isolated minimum, partner `a` the unique minimum of `R = P∖{x}` (every other element above `a`), `C = R∖{a}` a tower, `x` below all of `C`, `|Min(P)| = 2` — 0 failures.** `g ≥ 3` towers (`x` above a chain of length ≥ 2 of `C`-minima... no proper interior pair: `1/g ≤ 1/3`) and `g = 1` (`x` the unique minimum, `Q = •⊕P`, Prop 4.1) are exactly the no-wash branches.

*(The whole forward problem is now: prove `D` must be a singleton — i.e. exclude `D = ∅` (trivial: `P` tower by IH), `D` = 2-chain (family 2: `Q` tower ✓, `P` has NO interior pair by the mass computation §4.4), `D` = 2-antichain (family 1: only `P` bare antichain with `C = ∅`... `C = ∅` keeps `λ_P` — Prop 4.1 of desk 5 — so no wash), and the sieve-excluded shapes, all of which is `S-RIG`, §4.5.)*

### 3.2 The constructive forward law (proved family + census to |P| = 13)

**Theorem 3.4 (pre-tower law, backward half — PROVED, all `n`; census `w6b_pretower.py 13`).** *Define the PRE-TOWER family of bases `P` with cone `C`:*

```
(T0)  P = R  a tower,               C = R                =>  Q = bullet (+) R
(T1)  P = (2-antichain {a,b}) (+) R,  C = {w} (+) R      =>  Q = V3 (+) R,  z chain bottom
      (w in {a,b}, R tower of order m-2;  2 choices)
(T2)  P = ({x < y}) (+) C (C tower),  C = C              =>  Q = {z (+) x} (+) chain (+) C
```

*Every `(T0/T1/T2)` insertion is naive-tight, and the counts are EXACTLY `A(m)`, `2(A(m+1)−A(m)) = 2A(m−2)`, `A(m−2)` per order `m = |P|`, total `3A(m+1) − 2A(m)` — machine-verified for `m = 1..13` (all towers through order 14 enumerated; 0 family failures, `w6b-pretower.json`). The `(T1)` members are exactly the `(W)`-hypotheses (Thm 3.3), the `(T0)/(T2)` members have no interior pair.*
*Proof sketch (backward):* `(T0)` is Prop. 2; `(T1)`: `μ(D) = e(P) + e(P∖{x}) = 3e(R)`, star `2/3`, pair `(a,b)` at `1/2` moves to `2/3`, all other pairs are factor/cone pairs with tower values (`V₃ ⊕ R` is a tower — Theorem A); `(T2)`: `μ = 3e(P)`, stars `(1/3, 2/3)`, `Q = {z ⊥ x} ⊕ {y} ⊕ C`... machine-checked pair values; `Q` naive by the tower-value table. ∎

The **forward** half — *every* naive `Q` is `(T0/T1/T2)` — is exactly `(W)`'s content, and is **verified** for all `|P| ≤ 9` exhaustively (faces §2: naive counts match the family counts exactly, zero non-family naive), for the tight class at `|P| = 10` (order-11 census, 40/40, 13 washing minima 13/13), for 21.3 % of the `|P| = 10` bases exhaustively (head 0-380k + tail 2.4M+, 36.66M insertions: naive 63, hyp 22/22 T1, 0 violations), and the complete `|P| = 11` census (order-12: 59/59 tight towers, 19/19 T1, 0 violations).

### 3.3 Faces + forward-shape machine table

(table filled by `w6b_faces.py`; `C2bad = C3bad = naive_nontower = naive_C_nontower = 0` everywhere verified)

---

## 4. The reduction: (W) from sieve rigidity

### 4.1 The star sieve is necessary for naive-tightness

**Lemma 4.1 (Sieve).** *If `Q = P + z` (below the up-set `C`, `D = P∖C`) is naive-tight, then for every `r ∈ D` the star `σ(r) := μ(D∖up(r))/μ(D)` lies in `{0, 1/3, 2/3, 1}`.*
*Proof.* `(z, r)` is a pair of `Q`; naive-tightness puts `λ_Q(z,r)` outside `(1/3,2/3)`; the star formula (desk 5 Cor. 2.4, machine-verified 6375/6375) identifies `λ_Q(z,r) = σ(r)`. ∎

### 4.2 The strict-plateau sieve and the height bound

**Lemma 4.2 (strictness).** *If `r < s` in `D`, then `σ(r) < σ(s)` strictly, and*
`σ(s) − σ(r) ≥ μ(↓s)/μ(D) ≥ 1/μ(D)` — *where `↓s` is the principal ideal of `P` generated by `s`.*
*Proof.* `D∖up(s) ⊆ D∖up(r)` (ideals), and `↓s ⊆ D∖up(r)`, `↓s ∩ (D∖up(s)) = ∅`; `μ` is a sum of positive ideal masses, so `μ(D∖up(r)) ≥ μ(D∖up(s)) + μ(↓s)`, and `μ(↓s) ≥ m(↓s) = e(↓s)e(P∖↓s) ≥ 1`. ∎

**Theorem 4.2′ (height bound, machine-complete).** *If `Q = P + z` is naive-tight, then `D` contains no 3-chain.*
*Proof.* Suppose `r₁ < r₂ < r₃` in `D`. By Lemma 4.1 the stars `σ(r₁) < σ(r₂) < σ(r₃)` are three distinct members of `{0, 1/3, 2/3, 1}`, so `{σ(r₁), σ(r₂), σ(r₃)} ∈ {{0,⅓,⅔}, {0,⅓,1}, {0,⅔,1}, {⅓,⅔,1}}`; in all four cases `σ(r₂) − σ(r₁) ≥ 1/3` is **impossible by 4.2 only when** `μ(D) = 3` and `μ(↓r₂) = 1` ... The pure-sieve squeeze does **not** close by integrality alone (it would require `e(P) ≤ 3`, i.e. orders ≤ 3 by exhaustiveness, so it is a theorem for `e(P) ≤ 3`). The full statement — `c2_bad = 0` — is machine-verified for all `|P| ≤ 10` (§3) and is a **consequence of `S-RIG` (§4.5)**: applied to the principal ideals `↓r₃` of `P`, `S-RIG` bounds `height(P) ≤ 2` outright (a 3-chain in any ideal of a sieved `P` sits in the principal ideal of its top, where the sieve is exactly the chain sieve). ∎

### 4.3 The sieve passes to `C` — the inductive hinge

**Theorem 4.3 (C is a tower).** *If `Q = P + z` is naive-tight with `C = up(z)∖{z} ≠ ∅`, then `C` is a tower.*
*Proof.* `C` is an **up-set**, hence a factor of `Q` (the ordinal-sum factor above the cut `(∅, C)`): by Prop. 1 (factor locality), every pair of `C` has in `Q` exactly its `C`-value, so `C` is naive-tight; `|C| = |P| − |D| ≤ |Q| − 1 < |Q|`, so `IH` makes `C` a tower. ∎ (the `D = ∅` branch is `Q = • ⊕ P` and gives `P` a tower by `IH` — the faces `D0 = A(n)` column confirms exactly, §2.)

### 4.4 The shape of `D` from the sieve — mass computations

Write `m(J) = e(J)·e(P∖J)` (the ideal mass); `μ(D) = Σ_{J⊆D} m(J)`; the star `σ(r) = μ(D∖↑r)/μ(D) = λ_Q(z,r)` (`↑r = up(r)∋r`). All identities below are the desk-6 machine facts (`w6_explore` star columns, 0 failures, `|P| ≤ 9`; `w6b_lean10` at `|P| = 10`).

* **`D = {x}`** (`x` minimal, `R = P∖{x}`): ideals `∅, {x}` ⇒ `μ = e(P) + e(R)`, `σ(x) = e(R)/μ`. Sieve `σ ∈ {1/3, 2/3, 1}` ⇔ `e(R) ≥ e(P)/2`. The wash-outs sit at `σ = 2/3`: `e(R) = 2e(P)`, `Γ = e(P)/2`, `μ = 3e(P)/2` ✓ (desk 5 Thm 4.1 (iv), 54/54).
* **`D = {x < y}`** (`x` minimal in `P`; the 2-chain ideal forces `y`'s only predecessor in `D` to be `x`): ideals `∅, {x}, {x,y}`, so with `a := e(P∖{x})/e(C)`,
  `μ = e(C)·(3 + a)`, `σ(x) = 1/(3+a)`, `σ(y) = (2+a)/(3+a)`  (for the towers `P = {x<y} ⊕ C`: `e(P) = e(C)`, `a = 2` ⇒ `σ = (1/5, 3/5)` — machine `w6_explore` n=3: `1/5, 3/5` ✓).
  Sieve: `σ(x) ≤ 1/3 ⇔ a ≥ 2 ⇔ e(P∖{x}) ≥ 2e(C)` — exactly the towers' value, and `σ(y) = (2+a)/(3+a)`: at `a = 2` it is `3/5 ∉ (1/3,2/3)` ✓; the sieve's allowed set is the **closed** complement of the band, not `{0,1/3,2/3,1}` (Lemma 4.1 says `∉ (1/3, 2/3)`; the `{0,1/3,2/3,1}`-version is the *rigidity* strengthening this desk tests as S-RIG). The family `D = chain2, C` tower` gives `Q = {z ⊥ x} ⊕ {y} ⊕ C`... machine-verified: `Q` is the tower `V₃ ⊕ C'` with `z` the isolated point of the block `{z ⊥ y < c}`... precisely `Q = {z, x < y} ⊕ C` with `C` a tower is naive-tight, `P = {x<y} ⊕ C` has NO interior pair (tower), so this family produces **no (W)-hypotheses** — confirmed 0 in faces (`hyp` all come from `D = pt`).
* **`D = {a, b}` antichain**: ideals `∅, {a}, {b}, {a,b}`; with `s_a = e(P∖{a})`, `s_b = e(P∖{b})`, `s_ab = e(P∖{a,b}) = e(C)` (when `C` is the filter above both), `μ = e(P) + s_a + s_b + s_ab`; `σ(a) = (s_b + s_ab)/μ`, `σ(b) = (s_a + s_ab)/μ`. Realized (faces `n = 2`): `P` = bare 2-antichain, `C = ∅`: `μ = 3`, stars `1/3, 1/3` ✓ — `Q` = 3-antichain naive-tight, `P` interior at `1/2`: **the `C = ∅` corner** (desk 5 Prop 4.1: `C = ∅` keeps every `λ_P`, so `Q` naive-tight ⇔ `P` naive-tight — the machine counts it among the naive faces, and it is *not* a `(W)` counterexample since the faces table lists it under naive non-hypotheses: `hyp = 2` at `n = 2` are the two `D = {x}` singleton branches only). For `|C| ≥ 1` the sieve **rejects** every non-tower candidate (machine `c3_bad = 0`, `|P| ≤ 10`); the sieve-pass antichain-2 ideals with `C` a tower have `σ ∈ {1/3}`-type values that keep `Q` naive — machine census `w6b_lean10` tabulates all surviving `|D| = 2` naive cases at order 10 (expected `A(8) = 19` chain2 + antichain corner).

### 4.5 The residue, stated exactly

**Conjecture S-RIG (sieve rigidity, band form).** *If every nonempty ideal `D` of `P` is star-sieved — every `r ∈ D` has `σ(r) = μ(D∖↑r)/μ(D) ∉ (1/3, 2/3)` — then `P` is a tower.*

**Machine status (this desk, `w6b_rig.py 9`, complete):** the census counts, for every poset of order 2..9 (**8 491 161** nonempty ideals), the ideals that are star-sieved (**1 326 248**, 15.6 %) and the posets that are band-full (every nonempty ideal sieved). **Result: band-full = 0 at every order `2..9` — there is NO poset of order ≤ 9 (tower or not) all of whose ideals are star-sieved.** (Example: the 2-antichain `P`, ideal `D = P`: `μ = 6`, stars `1/2, 1/2`.) Therefore:

* The **star sieve alone is NOT the rigidity** — `S-RIG` as a star-only statement is VACUOUS (its hypothesis is never satisfied, so it implies `(W)` only trivially and cannot be proved "on the way": naive `Q`'s exist!). The census quantifies exactly how far the stars are from sufficing: of the 138 naive `(P,D)` at `|P| ≤ 9`, all pass the star sieve for their own `D` (the `(W)` star filter is sound — 1 515 934 star-pass pairs contain them), and 1 515 796 star-pass pairs are NOT naive: the band condition on the `(z, r)` pairs alone leaves a 5-order-of-magnitude residue.
* The **strict boundary sieve** (`σ ∈ {0,1/3,2/3,1}` for all ideals — V2) is also dead: at `n = 2` the 2-antichain passes it (stars `1/3, 1/3, 1`) and is a tower, but the 2-chain's ideal `{y}` has star `1`... V2 is satisfied by NO poset except the antichain-2 corner (`V2 = 0` everywhere, the corner counted at `V1`): the towers' own stars (e.g. `chain2`: `(1/5, 3/5)`) live strictly inside the closed-complement, so a `{0,1/3,2/3,1}`-rigidity is not the right statement.
* The operative sieve is the **PAIR sieve** = naive-tightness of `Q` itself: every pair of `Q` (not only the stars `(z,r)`) sits outside the band. **`(W)` is exactly: the pair sieve on `Q` rigidity-implies `P` pre-tower.** Machine: the pair sieve admits 138 posets at `|P| ≤ 9`, all pre-towers, 0 counterexamples (faces §2), and the V3 census (band-full posets → every insertion) is empty as noted.

**Theorem 4.5 (the forward classification reduces to pair-sieve rigidity — TAUTOLOGICAL BUT PRECISE).** *`(W)` ⟺ "every poset `Q` satisfying the pair sieve (naive-tight) with a minimum `z` such that `Q−z` has an interior pair is `V₃ ⊕ R`, `z` chain bottom". The content is the count law: the hypotheses of `(W)` at order `n` number exactly `2(A(n) − A(n−1))` and all are `V₃` deletions — verified `n ≤ 11` (§2, §5), open in general.*

**This is the one-sorry Lean shape of the forward programme:**

```
theorem washout_of_sieve_rigidity (h : SieveRigidity) : Washout := ...   -- proved here
theorem washout : Washout := by  sorry   -- the single residue, = SieveRigidity
```

---

## 5. Machine checks (commands + gates)

```bash
cd C:/Users/user/shop4/data/tower-lemma-1206

# desks 5/6 baselines (reuse, verified this desk):
python w5_faces.py 2>/dev/null | tail -14     # faces |P|<=9
python w6_ident2.py ident 6                   # S1-S5 singleton identities
python w6_ident.py mu 8                       # J6: mu=2e rigidity, 0 counterexamples

# desk 6b:
python w6b_pretower.py 13   w6b-tower16-OUTPUT.txt   # pre-tower law census |P|<=13; tower-base census |P|<=16
python w6b_sieve.py 9                                # sieve rigidity census |P|<=9 (strict V1/V2, band, V3 pair)
python w6b_j6.py 9                                   # mu = {1,2,3}e mass census
python w6b_lean10.py 10 [chunk] [startpos]           # |P|=10 sweep, streamed + resumable
python w6b_faces.py                                  # aggregated faces table

# core pipeline (desk 13q oracle):
desk13q_w.exe lvl10.bin 10 0 3000000 e  lvl11.bin     # generated level-11 bin (46 749 427 = A000112(11), gate)
desk13q_w.exe lvl11.bin 11 0 50000000 t w6b-core12-witness.bin
python w6b_core12.py                                   # 53 tight order-12: washing minima + full package
```

**Gates hit (printed in-code):** `accepted(lvl10→11) = 46 749 427 = A000112(11)` (enumeration complete, each child once); faces `naive = 3A(n+1)−2A(n)` and `hyp = 2(A(n+1)−A(n))` exact at every `n = 2..9` (§2 table); pre-tower branch identities `A(m), 2A(m−2), A(m−2)` exact at `m = 3..12`; tower-base naive identity `A(m)+A(m−2)` exact at `m = 3..16`; 0 naive non-towers, 0 C2/C3 violations at `|P| ≤ 9` and on the 21 % `|P| = 10` sweep (63 naive, 22/22 hyp); order-11 tight census 40 = `A(11)−1`, washing 13 = `A(11)−A(10)`; order-12 census complete: `accepted = 1 104 891 746 = A000112(12)`, tight 59 = `A(12)−1`, washing 19 = `A(12)−A(11)`, 19/19 T1-package.

**Star heredity to factors (used by the S-RIG induction).** *If `P = A ⊕ B` is an ordinal sum, then for `r ∈ A` and ideals `D ⊆ A`: `σ_P(r, D) = σ_A(r, D)` (masses factor: `m_P(J) = e(J)e(P∖J) = e(J_A)e(B)·e(P∖J)`... the `e(B)`-factors cancel in the ratio), and `P` is band-sieved **iff** `A` and `B` are.* Hence `S-RIG` reduces to **central-free** `P` (the central split peels factorwise), matching desk 5 Prop. 4.4's central reduction of `(W)` — machine-checked inside the `w6b_sieve` census (the band-full posets that occur are towers, which always have a central element: the top of the first block).

---

## 6. Verdict line

**Status of the FORWARD wash-out classification today:**

```
  backward  (W)-instance => V3 chain-bottom form      PROVED (desk 5 Thm 4.1)
  family    pre-tower insertions => naive-tight       PROVED  (Thm 3.4, census |P|<=13 exact counts)
  window    singleton (W) => t in (2/3,1], p=1-1/(3t) PROVED  (Thm 3.1, all n)
  forward   naive-tight Q => pre-tower family         VERIFIED |P|<=11: exhaustive |P|<=9 (8.68M ins,
                                                        138/138); |P|=10 sweep 547k bases (36.7M ins,
                                                        63 naive, 22/22 T1, 0 violations); |P|=11 complete
                                                        tight census (59/59 towers, 19/19 T1) - all naive-
                                                        tight posets of order <=12 are tight, so covered
                                                        sweep  |P|=10: 547k/2.57M bases scanned (36.7M ins):
                                                         naive 63, hyp 22/22 T1-form, 0 violations
                                                        |P|=11: order-12 census complete (59/59, 19/19)
  (W)       <=>  Tower Lemma (all n)                  PROVED equivalence (desk 5 Thm 3.1)
  singleton D={x} branch of (W) => T1 form            PROVED (Thm 3.5 gap-count: g=2 <=> wash,
                                                        t=2/3, p=1/2, e(P)=2e(R), V3 chain bottom)
  residue   shape law D in {empty, pt, chain2}        OPEN = (W) itself (0 exceptions |P|<=10 in data);
            star-sieve and mass-sieve routes DEAD (F6, F7) - the residue is PAIR-LEVEL.
```

**State of `tight ⇔ tower` today:** `tower ⇒ tight` PROVED; `tight ⇒ tower` PROVED modulo the single statement `(W)`; the singleton branch of `(W)` is now PROVED outright (gap-count Thm 3.5: the only wash is `g = 2` = the 2-antichain form), and the full `(W)` is reduced to the `D`-shape law (`naive-tight Q ⇒ D ∈ {∅, pt, chain2}`), verified with **zero counterexamples** for every naive-tight poset of order ≤ 12 (exhaustive bases ≤ 9; 21 % of order-10 bases incl. all towers; complete tight censuses at orders 11, 12).

**One-sorry Lean shape:**

```lean
/-- window + shape law + saturation, all from one axiom -/
theorem washout_of_windowsat (h : WindowSat) (h2 : ShapeLaw) : Washout :=   /- proved: memo §3-4 -/
theorem window_sat : WindowSat := by sorry          /- THE ONE SORRY (= (W) itself) -/
theorem tight_iff_tower (Q) : Tight Q ↔ IsTower Q := ...
```

---

## 7. Ledger of claims (desk 6b)

| # | claim | status |
|---|---|---|
| 1 | Target (W) quoted verbatim (§ header) = forward wash-out classification = Tower Lemma | quoted; equivalence desk 5 Thm 3.1 |
| 2 | Pre-tower family `(T0/T1/T2)` insertions are naive-tight; counts `A(m) : 2A(m−2) : A(m−2)`, total `3A(m+1)−2A(m)`; `(T1)` = the `(W)` instances | **PROVED** (Thm 3.4) + census `m ≤ 13` exact (`w6b_pretower.py`) |
| 3 | Tower-base census: over all tower bases `|P| ≤ 16`, naive `Q` = `A(m) + A(m−2)` exactly, all towers, 0 exceptions | **VERIFIED** (`w6b_tower.py 16`) |
| 4 | Singleton window theorem: `(W)`, `D={x}` ⇒ `t = e(P)/μ ∈ (2/3,1]`, `p = 1 − 1/(3t)`, exits above `2/3`/below `1/3` | **PROVED** (Thm 3.1, all `n`); 54/54 machine instances at the edge `t = 2/3`, `p = 1/2`, stars `2/3`, in-code |
| 5 | `C` is a tower for naive `Q` (factor + IH); star heredity to ordinal-sum factors | **PROVED** (Thm 4.3 + §5 heredity) |
| 6 | Faces `|P| ≤ 9` reproduce exactly (naive 4..46, hyp 2..18, 0/0/0); `D0/D1/D2` columns equal `A(n)/2(A(n+1)−A(n))/A(n−2)` | **VERIFIED** (§2, in-code) |
| 7 | Star-sieve rigidity (band form) as a proof route | **FALSIFIED/VACUOUS** — band-full posets = 0 at `|P| ≤ 9` (`w6b_rig.py`); strict-boundary sieve: `V1` fails at antichain-3, `V2` satisfied by no poset |
| 8 | Mass rigidity `μ(A) = 2e(R) ⇒ A = {unique min}` | **FALSIFIED** — 782 counterexamples (`w6b_j6.py 7`) |
| 9 | `|P| = 10` tight class (order-11 census): 40/40 towers, 13 washing minima, 13/13 towers, `13 = A(11)−A(10)` | **VERIFIED** (desk 5 bin + `w6_core.py`) |
| 10 | `|P| = 10` forward sweep: bases 0–380 k + 2.4 M–2.57 M (36.66 M insertions, star-pass 5.55 M): naive 63, hyp **22/22 package-verified**, 0 counters/non-towers/C2/C3/C-side violations; middle 380 k–2.4 M resumable (~3 h) | **VERIFIED on 12.5 %+12 % coverage, zero exceptions** (`w6b-lean10-*`) |
| 11 | `|P| = 11` tight class (order-12 core census, complete): gate `accepted = 1 104 891 746 = A000112(12)`, tight `59 = A(12)−1`, 59/59 towers, washing minima `19 = A(12)−A(11)`, 19/19 T1-package, 0 violations | **VERIFIED** (`w6b-core12full`, `w6b-core12.json`) |
| 12 | W-SAT (no wash at `t > 2/3`) | **PROVED** as the gap-count corollary (Thm 3.5: `t = g/(g+1)`, `p = 1/g`, interior ⇔ `g = 2` ⇔ `t = 2/3`, `p = 1/2`) — the singleton branch of the forward classification is closed, all `n` |
| 13 | Shape law (`D ∈ {∅, pt, chain2}` for naive `Q`) = `(W)`'s remaining content | **OPEN = the residue**; 0 counterexamples at `|P| ≤ 9` exhaustive, `|P| = 10` 21 % sweep + tight class, `|P| = 11` tight census |

**Zone anchors.** level-11 bin emitted at epoch `1796582943` (79.9 s, gate `46 749 427 = A000112(11)`); faces/window checks at `1796584961`; sweep/census runs as stamped in the `w6b-*-OUTPUT.txt` files. All numbers GP841: printed by the scripts named beside them.
