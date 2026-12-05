import Mathlib

/-!
# If 5 ∣ 1 + 2n² + 3m² then 5 ∣ n² − 1

The question asks: let `n` and `m` be integers such that `5` divides `1 + 2n² + 3m²`; show that `5` divides `n² − 1`.

Source: https://math.stackexchange.com/questions/4183071
-/

namespace OMA.S_mse_4183071

theorem main : ∀ n m : ℤ, 5 ∣ 1 + 2 * n ^ 2 + 3 * m ^ 2 → 5 ∣ n ^ 2 - 1 := by
  sorry

end OMA.S_mse_4183071
