import Mathlib

/-!
# Five-card poker hands, and five-card hands of one suit

There are `C(52, 5) = 2598960` five-card poker hands, and `C(13, 5) = 1287` of them contain only
diamonds.

Source: https://math.stackexchange.com/questions/2255598
-/

namespace OMA.S_mse_2255598

theorem main : Nat.choose 52 5 = 2598960 ∧ Nat.choose 13 5 = 1287 := by
  sorry

end OMA.S_mse_2255598
