import Mathlib

/-!
# n^2 + 1 is divisible by n + 1 only for n = 1

For positive integers `n`, `n + 1` divides `n² + 1` if and only if `n = 1`.

Source: https://math.stackexchange.com/questions/2751864
-/

namespace OMA.S_mse_2751864

theorem main : ∀ n : ℕ, 0 < n → (n + 1 ∣ n ^ 2 + 1 ↔ n = 1) := by
  sorry

end OMA.S_mse_2751864
