import Mathlib

/-!
# 34567² is not a perfect number

The question asks how to show that `34567²` is not a perfect number.

Source: https://math.stackexchange.com/questions/362932
-/

namespace OMA.S_mse_362932

theorem main : ¬ Nat.Perfect (34567 ^ 2) := by
  sorry

end OMA.S_mse_362932
