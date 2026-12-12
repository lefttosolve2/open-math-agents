import Mathlib

/-!
# f1 - f0 >= 0 when the x_i have unit squared norm

The question asks to show `a_1² + ... + a_n² - (a_1 x_1 + ... + a_n x_n)² ≥ 0` whenever `x_1² + ... + x_n² = 1`.
Formalized here: for `a x : Fin n → ℝ` with `∑ x_i ^ 2 = 1`, `∑ a_i ^ 2 - (∑ a_i * x_i) ^ 2 ≥ 0`.

Source: https://math.stackexchange.com/questions/1015290
-/

namespace OMA.S_mse_1015290

theorem main : ∀ (n : ℕ) (a x : Fin n → ℝ), ∑ i, x i ^ 2 = 1 → ∑ i, a i ^ 2 - (∑ i, a i * x i) ^ 2 ≥ 0 := by
  sorry

end OMA.S_mse_1015290
