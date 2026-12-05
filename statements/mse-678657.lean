import Mathlib

/-!
# 17 divides 6^(3n+2) − 2·29ⁿ

The question: show that `17` divides `6^(3n+2) − 2·29ⁿ` for all natural numbers `n`.

Source: https://math.stackexchange.com/questions/678657
-/

namespace OMA.S_mse_678657

theorem main : ∀ n : ℕ, (17 : ℤ) ∣ 6 ^ (3 * n + 2) - 2 * 29 ^ n := by
  sorry

end OMA.S_mse_678657
