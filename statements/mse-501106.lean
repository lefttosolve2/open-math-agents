import Mathlib

/-!
# abc = 1 implies a + b + c ≤ a² + b² + c² for real a, b, c

The question: for real `a, b, c` with `abc = 1`, prove `a + b + c ≤ a² + b² + c²`.

Source: https://math.stackexchange.com/questions/501106
-/

namespace OMA.S_mse_501106

theorem main : ∀ a b c : ℝ, a * b * c = 1 → a + b + c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  sorry

end OMA.S_mse_501106
