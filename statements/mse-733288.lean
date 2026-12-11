import Mathlib

/-!
# A monoid in which every element has finite order is a group

The question takes an associative binary structure with identity in which every element `s` has some `n_s > 0` with `s^{n_s} = e`, and asks to show it is a group.
Formalized here for a monoid: every element is a unit (two-sided invertible).

Source: https://math.stackexchange.com/questions/733288
-/

namespace OMA.S_mse_733288

theorem main : ∀ (M : Type) [Monoid M], (∀ s : M, ∃ n : ℕ, 0 < n ∧ s ^ n = 1) → ∀ s : M, IsUnit s := by
  sorry

end OMA.S_mse_733288
