import Mathlib

/-!
# 2 - 2*7 + 2*7^2 - ... + 2(-7)^n = (1 - (-7)^(n+1))/4

The question asks to prove `2 - 2·7 + 2·7^2 - ... + 2(-7)^n = (1 - (-7)^(n+1))/4` for every non-negative integer `n`.
Formalized here as `∑_{i=0}^n 2(-7)^i = (1 - (-7)^(n+1))/4` with rational values.

Source: https://math.stackexchange.com/questions/541653
-/

namespace OMA.S_mse_541653

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), 2 * (-7 : ℚ) ^ i = (1 - (-7 : ℚ) ^ (n + 1)) / 4 := by
  sorry

end OMA.S_mse_541653
