import OMAReductions.R_oeis_a392059_R1
import Mathlib

/-!
# Step `oeis-a392059.R1.H2.R1`: split off the least admissible `n = 1`

`H2` of that reduction makes `a n` a lower bound for the period set:

    ∀ n : ℕ, 0 < n → ∀ m ∈ {k : ℕ | IsPeriod n k}, (a n) ≤ m

The hypothesis `0 < n` is a legible **strict** lower bound, so its floor is `0` and the least admissible `n` is **`1`**. The split is by `n = 1` versus `n ≠ 1`.

| step | value |
|---|---|
| bound floor from `0 < n` | `0` |
| filters on `n` | **none** |
| least admissible | **`1`** |

**`(a n)` is parenthesised** in the statement — round 979's class again: a variation that is semantically invisible, so no check would catch its omission (only reading the
parent's text).

| variant | why invisible | round |
|---|---|---|
| anonymous binder | elaborates identically | 950 |
| unordered `Set` literal | no order on `Set` | 972 |
| **parenthesised term `(a n)`** | **`(a n)` = `a n`** | **979, 983** |

Second instance of this specific variant, and the third of the class. It is now common enough to expect: **a parenthesised atomic term is a fidelity feature, not a semantic one.**

**`m` is bound by the membership quantifier** (`∀ m ∈ {…}`) and again by the set-builder, so it supplies no axis (rounds 839–843). `n` alone is free.

**`(a n) ≤ m`** — the *sequence value* bounds the *member* from below, so the statement says `a n` is a minimum of the period set (not necessarily attained). A flipped `≤`
would state an upper bound and compile.

**The member condition `IsPeriod n k`** is a two-argument named predicate with `n` free inside it — so `n` appears both as the split variable and inside the set's defining
condition, which is what makes the split meaningful: restricting `n` changes which set is being bounded.

**Round 921's check passes by absence** — the conclusion names no numeral outside the set-builder (round 962's class).

**Round 980's unused-hypothesis check**: `main` uses both branches via the `by_cases` on `n = 1` — parameter peel, genuine decomposition.

Both branches substantive.

**A rejected candidate first**: `oeis-a120123.R1.H1` = `139968 ∈ {m | 0 < m ∧ IsDigitProductTotientSumFixedPoint m}` — **closed**, a literal membership with no free variable. Round 926's class; no parameter peel and no structural split available.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a392059_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction oeis-a392059.R1.H2.R1 of step oeis-a392059.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a392059_R1_H2_R1

open OMA.S_oeis_a392059

/-- The least admissible `n = 1`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∀ m ∈ {k : ℕ | IsPeriod n k}, (a n) ≤ m

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ m ∈ {k : ℕ | IsPeriod n k}, (a n) ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a392059_R1.H2 := by
  intro h1 h2 n hn0
  by_cases h : n = 1
  · exact h1 n hn0 h
  · exact h2 n hn0 h

end OMA.R_oeis_a392059_R1_H2_R1
