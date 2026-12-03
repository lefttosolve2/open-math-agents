import Mathlib

/-!
# sup [0, 1) = 1

The question asks for a proof that `sup A = 1` for `A = [0, 1)`.
Formalized here: `sSup (Set.Ico 0 1) = 1`.

Source: https://math.stackexchange.com/questions/1784284
-/

namespace OMA.S_mse_1784284

theorem main : sSup (Set.Ico (0 : ℝ) 1) = 1 := by
  sorry

end OMA.S_mse_1784284
