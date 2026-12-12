import Mathlib

/-!
# n^4 - 1 is divisible by 5 when 5 does not divide n

The question asks for a proof by exhaustion that `n^4 - 1` is divisible by `5` when `5` does not divide `n`.
Formalized here: for an integer `n` with `¬ 5 ∣ n`, `5 ∣ n ^ 4 - 1`.

Source: https://math.stackexchange.com/questions/1019348
-/

namespace OMA.S_mse_1019348

theorem main : ∀ n : ℤ, ¬ (5 : ℤ) ∣ n → (5 : ℤ) ∣ n ^ 4 - 1 := by
  sorry

end OMA.S_mse_1019348
