import Mathlib

/-!
# u, v, w independent ⇒ u + v, u − 3w, 2v − 3w independent

The question: `u, v, w ∈ ℝⁿ` are linearly independent; show that `u + v`, `u − 3w` and `2v − 3w` are linearly independent. A relation `a(u + v) + b(u − 3w) + c(2v − 3w) = 0` gives `a + b = a + 2c = −3b − 3c = 0`, so `a = b = c = 0`.

Source: https://math.stackexchange.com/questions/2953447
-/

namespace OMA.S_mse_2953447

theorem main : ∀ (n : ℕ) (u v w : Fin n → ℝ), LinearIndependent ℝ ![u, v, w] → LinearIndependent ℝ ![u + v, u - (3 : ℝ) • w, (2 : ℝ) • v - (3 : ℝ) • w] := by
  sorry

end OMA.S_mse_2953447
