import Mathlib

/-!
# 87! < 16! · 52^71

The question asks how to prove `87! < 16! · 52^71`.
Formalized here: as a statement about natural numbers.

Source: https://math.stackexchange.com/questions/2623366
-/

namespace OMA.S_mse_2623366

theorem main : Nat.factorial 87 < Nat.factorial 16 * 52 ^ 71 := by
  sorry

end OMA.S_mse_2623366
