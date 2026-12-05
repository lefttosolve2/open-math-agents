import Mathlib

/-!
# (a + b)^p ≤ C(p)·(a^p + b^p) for a, b > 0

The question: is there a constant `C = C(p)` depending only on `p ∈ ℕ` such that `(a + b)^p ≤ C(a^p + b^p)` for all `a, b > 0`? Answer: yes (for example `C = 2^p`).

Source: https://math.stackexchange.com/questions/150135
-/

namespace OMA.S_mse_150135

theorem main : ∀ p : ℕ, ∃ C : ℝ, ∀ a b : ℝ, 0 < a → 0 < b → (a + b) ^ p ≤ C * (a ^ p + b ^ p) := by
  sorry

end OMA.S_mse_150135
