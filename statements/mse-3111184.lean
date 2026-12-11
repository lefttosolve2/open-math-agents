import Mathlib

/-!
# n factorial exceeds (n/3)^n

The question asks to prove `n! > (n/3)^n` (without induction).
Formalized here for every natural `n ≥ 1` (at `n = 0` both sides equal 1), with the comparison in `ℝ`.

Source: https://math.stackexchange.com/questions/3111184
-/

namespace OMA.S_mse_3111184

theorem main : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) / 3) ^ n < (n.factorial : ℝ) := by
  sorry

end OMA.S_mse_3111184
