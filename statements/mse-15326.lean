import Mathlib

/-!
# 2^n is not divisible by 5 for any n

The question asks to prove that `2^n` is not divisible by `5` for any `n`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/15326
-/

namespace OMA.S_mse_15326

theorem main : ∀ n : ℕ, ¬ 5 ∣ 2 ^ n := by
  sorry

end OMA.S_mse_15326
