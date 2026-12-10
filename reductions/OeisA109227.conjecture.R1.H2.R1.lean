import OMAReductions.R_OeisA109227_conjecture_R1
import Mathlib

/-!
# Step `OeisA109227…R1.H2.R1`: halve the finite range `n ≤ 2`

`H2` of that reduction bounds the first values of the sequence:

    ∀ n : ℕ, n ≤ 2 → a n ≤ 11

The range `n ≤ 2` is the **three-element set** `{0, 1, 2}`, so the split is at `n ≤ 1` versus `n = 2`:

* `H1` — `n ≤ 1`, i.e. `n ∈ {0, 1}`: the first two values of the sequence, each checked against the bound `11`.
* `H2` — `n = 2`: the single third value `a 2`, checked against the same bound.

Both halves are nonempty (`n = 0`, `n = 2`), disjoint and exhaustive within `n ≤ 2`, so nothing is lost. Since the whole range
has only three elements, this is a genuine decomposition into two smaller finite verifications rather than a boundary peel of
an infinite range — the same finite-range halving shape as round 615.

**Round 696's check:** the conclusion predicate is `a n ≤ 11`. It appears in neither branch's hypotheses (which are the range
conditions `n ≤ 1` and `n = 2`). Neither branch is `P → P`: the range condition constrains `n`, while the conclusion constrains
the sequence value `a n`, so each branch still requires a computation.

**Rules checked before writing:** parent declares `namespace OMA.R_OeisA109227_conjecture_R1`; its
`open OeisA109227 (a)` is repeated below (round 621 — `a` is used unqualified, and the *selective* `(a)` form is preserved
rather than broadening it to the whole namespace); both branches nonempty (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `n ≤ 2 → a n ≤ 11`. All comparisons are on `ℕ`; no `ℕ∞`/`omega` caveat (rounds 664–667).
-/

-- Reduction OeisA109227.conjecture.R1.H2.R1 of step OeisA109227.conjecture.R1.H2
-- Credit: @thread3d

namespace OMA.R_OeisA109227_conjecture_R1_H2_R1

open OeisA109227 (a)

/-- The first two values, `n ∈ {0, 1}`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1 → a n ≤ 11

/-- The third value, `n = 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n = 2 → a n ≤ 11

theorem main : H1 → H2 → OMA.R_OeisA109227_conjecture_R1.H2 := by
  intro h1 h2 n hn2
  by_cases h : n ≤ 1
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_OeisA109227_conjecture_R1_H2_R1
