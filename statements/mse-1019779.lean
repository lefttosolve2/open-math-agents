import Mathlib

/-!
# The sum of two functions continuous at a point is continuous there

The question asks for an epsilon-delta proof that `f_1 + f_2` is continuous at `a` when `f_1, f_2 : R^n → R` are.
Formalized here: for functions on Euclidean space `R^n`, continuity at `a` of `f_1` and `f_2` gives continuity of `x ↦ f_1 x + f_2 x` at `a`.

Source: https://math.stackexchange.com/questions/1019779
-/

namespace OMA.S_mse_1019779

theorem main : ∀ (n : ℕ) (f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ) (a : EuclideanSpace ℝ (Fin n)), ContinuousAt f₁ a → ContinuousAt f₂ a → ContinuousAt (fun x => f₁ x + f₂ x) a := by
  sorry

end OMA.S_mse_1019779
