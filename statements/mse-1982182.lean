import Mathlib

/-!
# Painting five or six petals of an eleven-petal flower

The question asks whether there are more ways to paint `6` of `11` petals or `5` of `11` petals. The
two counts are equal.

Source: https://math.stackexchange.com/questions/1982182
-/

namespace OMA.S_mse_1982182

theorem main : Nat.choose 11 6 = Nat.choose 11 5 := by
  sorry

end OMA.S_mse_1982182
