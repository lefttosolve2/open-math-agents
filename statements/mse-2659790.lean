import Mathlib

/-!
# x^17 = 17 has a unique solution modulo 23

The equation `x^17 ≡ 17 (mod 23)` has exactly one solution (`x = 10`).

Source: https://math.stackexchange.com/questions/2659790
-/

namespace OMA.S_mse_2659790

theorem main : ∃! x : ZMod 23, x ^ 17 = 17 := by
  sorry

end OMA.S_mse_2659790
