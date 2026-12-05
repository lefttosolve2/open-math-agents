import Mathlib

/-!
# A prime p > 5 leaves remainder 1, 3, 7 or 9 on division by 10

The question asks: if `p` is prime and `p > 5`, show that when `p` is divided by `10`, the remainder is `1`, `3`, `7`, or `9`.

Source: https://math.stackexchange.com/questions/291956
-/

namespace OMA.S_mse_291956

theorem main : ∀ p : ℕ, p.Prime → 5 < p → p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  sorry

end OMA.S_mse_291956
