import Mathlib

/-!
# All integers n with n + 1 ∣ n^3 + 2

The question asks to find all `n ∈ ℤ` such that `n + 1` divides `n^3 + 2`. The answer is `n = 0` or `n = -2`, since `n^3 + 2 = (n + 1)(n^2 - n + 1) + 1`.

Source: https://math.stackexchange.com/questions/2454928
-/

namespace OMA.S_mse_2454928

theorem main : ∀ n : ℤ, n + 1 ∣ n ^ 3 + 2 ↔ n = 0 ∨ n = -2 := by
  sorry

end OMA.S_mse_2454928
