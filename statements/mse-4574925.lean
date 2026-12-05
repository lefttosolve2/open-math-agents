import Mathlib

/-!
# 11 divides 3^(2n+2) + 2^(6n+1)

The question asks to show `11 ∣ 3^(2n+2) + 2^(6n+1)` for `n ∈ ℕ`. Formalized for every natural number `n` (it also holds at `n = 0`).

Source: https://math.stackexchange.com/questions/4574925
-/

namespace OMA.S_mse_4574925

theorem main : ∀ n : ℕ, 11 ∣ 3 ^ (2 * n + 2) + 2 ^ (6 * n + 1) := by
  sorry

end OMA.S_mse_4574925
