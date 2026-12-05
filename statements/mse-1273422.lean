import Mathlib

/-!
# (1 + x)ⁿ > 1 + nx + nx² for x > 0, n ≥ 3

The question asks to prove by induction that `(1 + x)ⁿ > 1 + nx + nx²` for real `x > 0` and `n ≥ 3`.

Source: https://math.stackexchange.com/questions/1273422
-/

namespace OMA.S_mse_1273422

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ x : ℝ, 0 < x → (1 + x) ^ n > 1 + n * x + n * x ^ 2 := by
  sorry

end OMA.S_mse_1273422
