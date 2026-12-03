import Mathlib

/-!
# A monotone function on [a, b] is bounded

The question asks whether every monotonic function on `[a, b]` is bounded.
Formalized here: a function monotone on `[a, b]` has bounded image.

Source: https://math.stackexchange.com/questions/1472820
-/

namespace OMA.S_mse_1472820

theorem main : ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → MonotoneOn f (Set.Icc a b) → BddAbove (f '' Set.Icc a b) ∧ BddBelow (f '' Set.Icc a b) := by
  sorry

end OMA.S_mse_1472820
