import Mathlib

/-!
# Factoring n^5 + n + 1

The question asks how to factor `n⁵ + n + 1`.
Formalized here: `n⁵ + n + 1 = (n² + n + 1)(n³ - n² + 1)` over the integers.

Source: https://math.stackexchange.com/questions/1146569
-/

namespace OMA.S_mse_1146569

theorem main : ∀ n : ℤ, n ^ 5 + n + 1 = (n ^ 2 + n + 1) * (n ^ 3 - n ^ 2 + 1) := by
  sorry

end OMA.S_mse_1146569
