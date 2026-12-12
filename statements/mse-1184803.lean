import Mathlib

/-!
# The additive group ℚ is not cyclic

The question: understand the proof that `ℚ` is not cyclic. If `g` generated `ℚ`, then `g ≠ 0` (else `1` is not a multiple) and `g/2 = n g` for an integer `n`, so `2n = 1`, impossible.

Source: https://math.stackexchange.com/questions/1184803
-/

namespace OMA.S_mse_1184803

theorem main : ¬ IsAddCyclic ℚ := by
  sorry

end OMA.S_mse_1184803
