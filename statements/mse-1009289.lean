import Mathlib

/-!
# A continuous function is a difference of two nonnegative continuous functions

The question asks to prove that every continuous function `f` can be written `f = g - h` with `g`, `h` nonnegative and continuous.
Formalized here for `f : ℝ → ℝ`.

Source: https://math.stackexchange.com/questions/1009289
-/

namespace OMA.S_mse_1009289

theorem main : ∀ f : ℝ → ℝ, Continuous f → ∃ g h : ℝ → ℝ, Continuous g ∧ Continuous h ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, 0 ≤ h x) ∧ f = g - h := by
  sorry

end OMA.S_mse_1009289
