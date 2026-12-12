import Mathlib

/-!
# 11·3^n + 3·7^n - 6 is divisible by 8

The question asks to prove that `11·3^n + 3·7^n - 6` is divisible by `8` for all `n ∈ ℕ`.
Formalized here over the integers for every natural `n`.

Source: https://math.stackexchange.com/questions/2115633
-/

namespace OMA.S_mse_2115633

theorem main : ∀ n : ℕ, (8 : ℤ) ∣ 11 * 3 ^ n + 3 * 7 ^ n - 6 := by
  sorry

end OMA.S_mse_2115633
