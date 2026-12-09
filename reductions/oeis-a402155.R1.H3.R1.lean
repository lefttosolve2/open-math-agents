import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
# Step `oeis-a402155.R1.H3.R1`: split on the index `n = 1`

`H3` of that reduction: for every `m ≥ 1`, every index `n ≥ 1` at which the sequence takes the value `-m` has an
**earlier** index `k < n` at which it takes the value `+m`:

    ∀ m, 1 ≤ m → ∀ n, 1 ≤ n → a n = -m → ∃ k, 1 ≤ k ∧ k < n ∧ a k = m

The split is by `n = 1` versus `n > 1`, and the two branches differ in kind:

* `H1` — `n = 1`. There is **no** `k` with `1 ≤ k < 1`, so the conclusion is unsatisfiable; the implication can
  therefore only hold because its premise `a 1 = -m` is **false**. The content of this branch is the
  non-negativity of the first term, `a 1 ≠ -m` for `m ≥ 1` — a genuine statement about the initial value, not a
  formality.
* `H2` — `n > 1`. Here a predecessor exists in principle and the existence claim has real content: one must
  locate an earlier index carrying the opposite value.

The branches are exhaustive and decidable, and `main` supplies them by `by_cases` on `n = 1`, so the
`n = 1` case is isolated rather than being carried along in the general argument where it contributes nothing.
-/

-- Reduction oeis-a402155.R1.H3.R1 of step oeis-a402155.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a402155_R1_H3_R1

open OMA.S_oeis_a402155

/-- The base index `n = 1`, where no predecessor exists. -/
def H1 : Prop :=
  ∀ m : ℤ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n → n = 1 → a n = -m →
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = m

/-- The case `1 < n`, where a predecessor exists. -/
def H2 : Prop :=
  ∀ m : ℤ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n → n ≠ 1 → a n = -m →
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = m

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1.H3 := by
  intro h1 h2 m hm n hn
  by_cases h : n = 1
  · exact h1 m hm n hn h
  · exact h2 m hm n hn h

end OMA.R_oeis_a402155_R1_H3_R1
