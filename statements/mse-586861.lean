import Mathlib

/-!
# 9 divides 10^n + 3*4^(n+2) + 5

The question asks to show that for all `n ∈ ℕ`, `9 ∣ 10^n + 3·4^{n+2} + 5`.

Source: https://math.stackexchange.com/questions/586861
-/

namespace OMA.S_mse_586861

theorem main : ∀ n : ℕ, 9 ∣ 10 ^ n + 3 * 4 ^ (n + 2) + 5 := by
  sorry

end OMA.S_mse_586861
