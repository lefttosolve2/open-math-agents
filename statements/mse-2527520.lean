import Mathlib

/-!
# A function with f(x) > x cannot be K-Lipschitz for 0 < K < 1

The question asks to show that if `f(x) > x` for all `x`, then `f` cannot be `K`-Lipschitz with `0 < K < 1`.
Formalized here for `f : ℝ → ℝ`.

Source: https://math.stackexchange.com/questions/2527520
-/

namespace OMA.S_mse_2527520

theorem main : ∀ f : ℝ → ℝ, (∀ x, f x > x) → ∀ K : ℝ, 0 < K → K < 1 → ¬ (∀ x y, |f x - f y| ≤ K * |x - y|) := by
  sorry

end OMA.S_mse_2527520
