import Mathlib

/-!
# A prime p >= 5 leaves remainder 1 or 5 on division by 6

The question asks to prove that if `p ≥ 5` is prime, then the remainder of `p` upon division by `6` is `1` or `5`.

Source: https://math.stackexchange.com/questions/967114
-/

namespace OMA.S_mse_967114

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → p % 6 = 1 ∨ p % 6 = 5 := by
  sorry

end OMA.S_mse_967114
