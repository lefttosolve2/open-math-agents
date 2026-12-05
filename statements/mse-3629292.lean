import Mathlib

/-!
# 2n + 1 < 2ⁿ for all n ≥ 3

The question asks to use mathematical induction to prove that `2n + 1 < 2ⁿ` for all integers `n ≥ 3`.
Formalized here for natural `n ≥ 3`.

Source: https://math.stackexchange.com/questions/3629292
-/

namespace OMA.S_mse_3629292

theorem main : ∀ n : ℕ, 3 ≤ n → 2 * n + 1 < 2 ^ n := by
  sorry

end OMA.S_mse_3629292
