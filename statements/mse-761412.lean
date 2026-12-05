import Mathlib

/-!
# ((n+1)/e)^n < n! for n ≥ 1

The question asks about the inequality `((n+1)/e)^n < n!`. Formalized for `n ≥ 1` (at `n = 0` both sides equal `1`).

Source: https://math.stackexchange.com/questions/761412
-/

namespace OMA.S_mse_761412

theorem main : ∀ n : ℕ, 1 ≤ n → (((n : ℝ) + 1) / Real.exp 1) ^ n < (Nat.factorial n : ℝ) := by
  sorry

end OMA.S_mse_761412
