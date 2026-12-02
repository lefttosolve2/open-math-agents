import Mathlib

/-!
# 13^n - 4^n is divisible by 9

The question asks to prove that `13^n - 4^n` is divisible by `9` for every integer `n ≥ 1`.
Formalized here: `9 ∣ 13 ^ n - 4 ^ n` for every natural number `n`.

Source: https://math.stackexchange.com/questions/2000175
-/

namespace OMA.S_mse_2000175

theorem main : ∀ n : ℕ, 9 ∣ 13 ^ n - 4 ^ n := by
  sorry

end OMA.S_mse_2000175
