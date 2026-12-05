import Mathlib

/-!
# n^3 + 11n is divisible by 6

The question asks for an induction proof that `n³ + 11n` is divisible by `6` for every positive integer `n`.
Formalized here: `6 ∣ n ^ 3 + 11 * n` for every natural number `n`.

Source: https://math.stackexchange.com/questions/1204306
-/

namespace OMA.S_mse_1204306

theorem main : ∀ n : ℕ, 6 ∣ n ^ 3 + 11 * n := by
  sorry

end OMA.S_mse_1204306
