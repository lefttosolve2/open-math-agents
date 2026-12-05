import Mathlib

/-!
# |P(N)| ≤ |R|

The question asks for a proof that the power set of the naturals has cardinality at most that of the reals.
Formalized here: `Cardinal.mk (Set ℕ) ≤ Cardinal.mk ℝ`.

Source: https://math.stackexchange.com/questions/3989455
-/

namespace OMA.S_mse_3989455

theorem main : Cardinal.mk (Set ℕ) ≤ Cardinal.mk ℝ := by
  sorry

end OMA.S_mse_3989455
