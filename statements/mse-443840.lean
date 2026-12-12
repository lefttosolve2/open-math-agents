import Mathlib

/-!
# a^(m+n) = a^m a^n

The question asks how to prove `a^(m+n) = a^m a^n`.
Formalized here: for a real `a` and natural exponents `m, n`.

Source: https://math.stackexchange.com/questions/443840
-/

namespace OMA.S_mse_443840

theorem main : ∀ (a : ℝ) (m n : ℕ), a ^ (m + n) = a ^ m * a ^ n := by
  sorry

end OMA.S_mse_443840
