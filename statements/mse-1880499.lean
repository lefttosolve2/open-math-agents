import Mathlib

/-!
# 4 never divides n² − 3

The question asks to prove that if `n` is an integer then `4` does not divide `n² − 3`.
Formalized here for every integer `n`.

Source: https://math.stackexchange.com/questions/1880499
-/

namespace OMA.S_mse_1880499

theorem main : ∀ n : ℤ, ¬ (4 : ℤ) ∣ n ^ 2 - 3 := by
  sorry

end OMA.S_mse_1880499
