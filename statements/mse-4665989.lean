import Mathlib

/-!
# n² + m² + l² = mn + nl + ml forces n = m = l

The question asks how to show `n = m = l` from `n² + m² + l² = mn + nl + ml`.
Formalized here: for real numbers.

Source: https://math.stackexchange.com/questions/4665989
-/

namespace OMA.S_mse_4665989

theorem main : ∀ n m l : ℝ, n ^ 2 + m ^ 2 + l ^ 2 = m * n + n * l + m * l → n = m ∧ m = l := by
  sorry

end OMA.S_mse_4665989
