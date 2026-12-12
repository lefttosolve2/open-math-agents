import Mathlib

/-!
# The square of a rational number is rational

The question asks for a proof that for `f(x) = x^2` on the reals, `f[Q] ⊆ Q`.
Formalized here: the image of the rationals (inside the reals) under `x ↦ x^2` lies in the rationals.

Source: https://math.stackexchange.com/questions/1739887
-/

namespace OMA.S_mse_1739887

theorem main : (fun x : ℝ => x ^ 2) '' Set.range (Rat.cast : ℚ → ℝ) ⊆ Set.range (Rat.cast : ℚ → ℝ) := by
  sorry

end OMA.S_mse_1739887
