import OMAStatements.S_oeis_a270533
import Mathlib

-- Reduction oeis-a270533.R1 of A270533
-- Credit: @theopavlove
-- fleet worker 9
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a270533: finite initial range, and the open large-n rest

* `H1`: the statement of `main` for `n ≤ 20824` (the largest listed unique value).
  A finite statement, in principle kernel-checkable by exhaustive search of
  representations.
* `H2`: for every `n > 20824`, one has `1 < a n` (hence `0 < a n` and
  `a n ≠ 1`). This is the open tail of the conjecture.
-/

namespace OMA.R_oeis_a270533_R1

open OMA.S_oeis_a270533

/-- The finite range through the largest listed unique value. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 20824 →
    0 < a n ∧ (a n = 1 →
      n ∈ ({0, 20, 22, 70, 87, 167, 252, 388, 562, 636, 658, 873, 2598, 14979, 18892, 20824} :
        Finset ℕ))

/-- The open large-n part: at least two representations. -/
def H2 : Prop :=
  ∀ n : ℕ, 20824 < n → 1 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270533.main := by
  intro h1 h2 n
  by_cases h : n ≤ 20824
  · exact h1 n h
  · have hgt : 20824 < n := Nat.lt_of_not_ge h
    have ha : 1 < a n := h2 n hgt
    refine ⟨?_, ?_⟩
    · exact Nat.zero_lt_of_lt ha
    · intro heq
      exact (False.elim ((Nat.ne_of_gt ha) heq))

end OMA.R_oeis_a270533_R1
