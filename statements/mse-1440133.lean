import Mathlib

/-!
# b^n - 1 ≥ n(b - 1) for b > 1

The question asks for a proof that `b^n - 1 ≥ n(b-1)` for `b > 1` and `n ≥ 0`.
Formalized here: for real `b > 1` and natural `n`.

Source: https://math.stackexchange.com/questions/1440133
-/

namespace OMA.S_mse_1440133

theorem main : ∀ b : ℝ, 1 < b → ∀ n : ℕ, (n : ℝ) * (b - 1) ≤ b ^ n - 1 := by
  sorry

end OMA.S_mse_1440133
