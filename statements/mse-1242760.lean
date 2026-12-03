import Mathlib

/-!
# n^2 - 7n - 2 is divisible by 2

The question asks for an induction proof that `n² − 7n − 2` is divisible by 2.
Formalized here: for every integer `n`, `2 ∣ n ^ 2 - 7 * n - 2`.

Source: https://math.stackexchange.com/questions/1242760
-/

namespace OMA.S_mse_1242760

theorem main : ∀ n : ℤ, 2 ∣ n ^ 2 - 7 * n - 2 := by
  sorry

end OMA.S_mse_1242760
