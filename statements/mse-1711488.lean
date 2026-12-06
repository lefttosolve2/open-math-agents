import Mathlib

/-!
# Every positive power of 6 ends in 6

The question asks how to prove that every power of `6` ends in `6`.
Formalized here for exponents `n ≥ 1` (`6⁰ = 1`).

Source: https://math.stackexchange.com/questions/1711488
-/

namespace OMA.S_mse_1711488

theorem main : ∀ n : ℕ, 1 ≤ n → 6 ^ n % 10 = 6 := by
  sorry

end OMA.S_mse_1711488
