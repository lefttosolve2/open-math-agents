import Mathlib

/-!
# 3^(2n) - 1 is divisible by 8

The question asks how to show `3^(2n) - 1 ≡ 0 (mod 8)`.
Formalized here: for every natural number `n`, the integer `3 ^ (2 * n) - 1` is divisible by `8`.

Source: https://math.stackexchange.com/questions/1775462
-/

namespace OMA.S_mse_1775462

theorem main : ∀ n : ℕ, (8 : ℤ) ∣ 3 ^ (2 * n) - 1 := by
  sorry

end OMA.S_mse_1775462
