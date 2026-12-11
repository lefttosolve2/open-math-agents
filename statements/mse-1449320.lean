import Mathlib

/-!
# 2^n > n⁴ for all n ≥ 17

The question asks to prove `2^n > n⁴` for all `n ≥ 17`.

Source: https://math.stackexchange.com/questions/1449320
-/

namespace OMA.S_mse_1449320

theorem main : ∀ n : ℕ, 17 ≤ n → n ^ 4 < 2 ^ n := by
  sorry

end OMA.S_mse_1449320
