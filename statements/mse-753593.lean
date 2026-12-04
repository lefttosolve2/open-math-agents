import Mathlib

/-!
# (1 + a/b)^n + (1 + b/a)^n >= 2^(n+1)

The question asks to prove `(1 + a/b)^n + (1 + b/a)^n ≥ 2^(n+1)` for positive reals `a, b` and natural `n`.
Formalized here exactly so.

Source: https://math.stackexchange.com/questions/753593
-/

namespace OMA.S_mse_753593

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ, (2 : ℝ) ^ (n + 1) ≤ (1 + a / b) ^ n + (1 + b / a) ^ n := by
  sorry

end OMA.S_mse_753593
