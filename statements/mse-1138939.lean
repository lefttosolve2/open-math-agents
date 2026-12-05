import Mathlib

/-!
# n² − 2n − 1 > 0 for n ≥ 3

The question asks: to prove by induction that `n² − 2n − 1 > 0` for `n ≥ 3`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1138939
-/

namespace OMA.S_mse_1138939

theorem main : ∀ n : ℕ, 3 ≤ n → (0 : ℤ) < (n : ℤ) ^ 2 - 2 * n - 1 := by
  sorry

end OMA.S_mse_1138939
