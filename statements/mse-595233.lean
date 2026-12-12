import Mathlib

/-!
# 5^n - 1 is divisible by 4

The question asks for a proof (by induction) that `5^n - 1` is divisible by `4`.
Formalized here: for every natural number `n`, `4 ∣ 5 ^ n - 1`.

Source: https://math.stackexchange.com/questions/595233
-/

namespace OMA.S_mse_595233

theorem main : ∀ n : ℕ, 4 ∣ 5 ^ n - 1 := by
  sorry

end OMA.S_mse_595233
