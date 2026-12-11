import Mathlib

/-!
# The zero set of a continuous f on [a, b] has a minimum if non-empty

The question asks how to show that the zero set of a continuous `f : [a, b] → ℝ` has a minimum if it is non-empty.
Formalized here for `f` continuous on `[a, b]`.

Source: https://math.stackexchange.com/questions/2221588
-/

namespace OMA.S_mse_2221588

theorem main : ∀ (a b : ℝ) (f : ℝ → ℝ), ContinuousOn f (Set.Icc a b) → (Set.Icc a b ∩ f ⁻¹' {0}).Nonempty → ∃ m, IsLeast (Set.Icc a b ∩ f ⁻¹' {0}) m := by
  sorry

end OMA.S_mse_2221588
