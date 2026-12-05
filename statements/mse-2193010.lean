import Mathlib

/-!
# 8 divides n^(n+1) + (n+1)^n - 1 for n > 1

The question asks to prove that `8 ∣ n^(n+1) + (n+1)^n - 1` for all natural numbers `n > 1`.

Source: https://math.stackexchange.com/questions/2193010
-/

namespace OMA.S_mse_2193010

theorem main : ∀ n : ℕ, 2 ≤ n → 8 ∣ n ^ (n + 1) + (n + 1) ^ n - 1 := by
  sorry

end OMA.S_mse_2193010
