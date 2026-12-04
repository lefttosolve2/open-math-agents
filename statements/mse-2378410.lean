import Mathlib

/-!
# f(g(x)) = x^2, g(f(x)) = x^3, g(16) = 16 gives log_2 g(4) = 4/3

The question gives functions with `f(g(x)) = x^2` and `g(f(x)) = x^3` for all `x ≥ 1`, `g(16) = 16`, and lets us assume `f(x) ≥ 1` and `g(x) ≥ 1` for `x ≥ 1`; it asks for `log_2 g(4)`.
Formalized here for real functions with exactly those hypotheses: the answer is `4/3`.

Source: https://math.stackexchange.com/questions/2378410
-/

namespace OMA.S_mse_2378410

theorem main : ∀ f g : ℝ → ℝ, (∀ x ≥ 1, f (g x) = x ^ 2) → (∀ x ≥ 1, g (f x) = x ^ 3) → (∀ x ≥ 1, 1 ≤ f x) → (∀ x ≥ 1, 1 ≤ g x) → g 16 = 16 → Real.logb 2 (g 4) = 4 / 3 := by
  sorry

end OMA.S_mse_2378410
