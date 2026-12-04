import Mathlib

/-!
# Every integer n > 2 is divisible by 4 or by an odd prime

The question asks whether each integer `n > 2` is divisible by `4` or by an odd prime.
Formalized here for natural numbers `n > 2`.

Source: https://math.stackexchange.com/questions/2342992
-/

namespace OMA.S_mse_2342992

theorem main : ∀ n : ℕ, 2 < n → 4 ∣ n ∨ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  sorry

end OMA.S_mse_2342992
