import Mathlib

/-!
# x^(1/3) + x^(1/2) = 1 has a real solution

The question asks for a proof that there is at least one real `x` with `x^(1/3) + x^(1/2) = 1`.
Formalized here: there is `x ≥ 0` with `x^(1/3) + x^(1/2) = 1` (real powers).

Source: https://math.stackexchange.com/questions/818472
-/

namespace OMA.S_mse_818472

theorem main : ∃ x : ℝ, 0 ≤ x ∧ x ^ (1 / 3 : ℝ) + x ^ (1 / 2 : ℝ) = 1 := by
  sorry

end OMA.S_mse_818472
