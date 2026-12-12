import Mathlib

/-!
# Bernoulli: (1-a)^n >= 1 - n a for a <= 2

The question asks for an induction proof of `(1-a)^n ≥ 1 - na` for `n ≥ 1` and appropriate `a`.
Formalized here: for real `a ≤ 2` and every natural `n`.

Source: https://math.stackexchange.com/questions/1575679
-/

namespace OMA.S_mse_1575679

theorem main : ∀ a : ℝ, a ≤ 2 → ∀ n : ℕ, 1 - n * a ≤ (1 - a) ^ n := by
  sorry

end OMA.S_mse_1575679
