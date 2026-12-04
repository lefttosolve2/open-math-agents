import Mathlib

/-!
# If x_1 ... x_n >= ... with product at least 1 then (1+x_1)...(1+x_n) >= 2^n

The question asks to show that `1 <= x_1 x_2 ... x_n` implies `2^n <= (1 + x_1)(1 + x_2)...(1 + x_n)`.
Formalized here for positive reals `x_i`.

Source: https://math.stackexchange.com/questions/1266094
-/

namespace OMA.S_mse_1266094

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, 0 < x i) → 1 ≤ ∏ i, x i → (2 : ℝ) ^ n ≤ ∏ i, (1 + x i) := by
  sorry

end OMA.S_mse_1266094
