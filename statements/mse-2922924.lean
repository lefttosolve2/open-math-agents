import Mathlib

/-!
# [0,1] and [0,1/100] have the same cardinality

The question asks for a bijection showing `[0, 1]` and `[0, 1/100]` have the same cardinality.
Formalized here: there is an equivalence between `Set.Icc (0:ℝ) 1` and `Set.Icc (0:ℝ) (1/100)`.

Source: https://math.stackexchange.com/questions/2922924
-/

namespace OMA.S_mse_2922924

theorem main : Nonempty (Set.Icc (0 : ℝ) 1 ≃ Set.Icc (0 : ℝ) (1 / 100)) := by
  sorry

end OMA.S_mse_2922924
