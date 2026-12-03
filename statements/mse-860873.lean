import Mathlib

/-!
# The binomial coefficients C(15,5) and C(14,6) are equal

The question asks for a combinatorial reading of `C(15, 5) = C(14, 6)`, which both equal `3003`.

Source: https://math.stackexchange.com/questions/860873
-/

namespace OMA.S_mse_860873

theorem main : Nat.choose 15 5 = Nat.choose 14 6 := by
  sorry

end OMA.S_mse_860873
