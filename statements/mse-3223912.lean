import Mathlib

/-!
# For every n, 3 or 13 divides 3^n + 13n^2 + 38

The question asks to prove that for all `n ∈ ℕ`, either `3` or `13` divides `3^n + 13n^2 + 38`.

Source: https://math.stackexchange.com/questions/3223912
-/

namespace OMA.S_mse_3223912

theorem main : ∀ n : ℕ, 3 ∣ 3 ^ n + 13 * n ^ 2 + 38 ∨ 13 ∣ 3 ^ n + 13 * n ^ 2 + 38 := by
  sorry

end OMA.S_mse_3223912
