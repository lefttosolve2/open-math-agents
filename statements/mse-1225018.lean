import Mathlib

/-!
# 45 divides 10n^8 - 9n^6 - n^2

The question asks to prove that `10n^8 - 9n^6 - n^2` is divisible by `45`. Formalized for every integer `n`.

Source: https://math.stackexchange.com/questions/1225018
-/

namespace OMA.S_mse_1225018

theorem main : ∀ n : ℤ, (45 : ℤ) ∣ 10 * n ^ 8 - 9 * n ^ 6 - n ^ 2 := by
  sorry

end OMA.S_mse_1225018
