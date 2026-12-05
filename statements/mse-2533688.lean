import Mathlib

/-!
# (1 + r/2^n)^(2^n) < 1/(1-r) for 0 < r < 1

The question asks to prove that for real `0 < r < 1` and every `n ∈ ℕ`, `a_n = (1 + r/2ⁿ)^(2ⁿ) < 1/(1-r)`.
Formalized here for every `n : ℕ` (the bound holds for `n = 0` as well).

Source: https://math.stackexchange.com/questions/2533688
-/

namespace OMA.S_mse_2533688

theorem main : ∀ r : ℝ, 0 < r → r < 1 → ∀ n : ℕ, (1 + r / 2 ^ n) ^ (2 ^ n) < 1 / (1 - r) := by
  sorry

end OMA.S_mse_2533688
