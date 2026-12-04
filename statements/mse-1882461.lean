import Mathlib

/-!
# sqrt(2^n - 1) is irrational for n > 1

The question asks to prove that `√(2ⁿ − 1)` is irrational for every integer `n > 1`.

Source: https://math.stackexchange.com/questions/1882461
-/

namespace OMA.S_mse_1882461

theorem main : ∀ n : ℕ, 1 < n → Irrational (Real.sqrt (2 ^ n - 1)) := by
  sorry

end OMA.S_mse_1882461
