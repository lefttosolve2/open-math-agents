import Mathlib

/-!
# 7^(2n) - 48n - 1 is divisible by 2304

The question asks to prove that `7^{2n} - 48n - 1` is divisible by `2304` for all `n ∈ ℕ`.
Formalized here over the integers for every natural `n`.

Source: https://math.stackexchange.com/questions/600672
-/

namespace OMA.S_mse_600672

theorem main : ∀ n : ℕ, (2304 : ℤ) ∣ 7 ^ (2 * n) - 48 * n - 1 := by
  sorry

end OMA.S_mse_600672
