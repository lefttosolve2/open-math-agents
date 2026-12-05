import Mathlib

/-!
# 288 ∣ 7^{2n+1} − 48n − 7

The question asks to prove that `288 ∣ 7^{2n+1} − 48n − 7` for all nonnegative integers `n`.
Formalized here in the integers.

Source: https://math.stackexchange.com/questions/524106
-/

namespace OMA.S_mse_524106

theorem main : ∀ n : ℕ, (288 : ℤ) ∣ 7 ^ (2 * n + 1) - 48 * n - 7 := by
  sorry

end OMA.S_mse_524106
