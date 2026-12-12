import Mathlib

/-!
# x² + y² = 2015 has no integer solutions

The question asks to find all integer solutions of `x² + y² = 2015`. There are none; formalized here as that statement over ℤ.

Source: https://math.stackexchange.com/questions/2329483
-/

namespace OMA.S_mse_2329483

theorem main : ∀ x y : ℤ, x ^ 2 + y ^ 2 ≠ 2015 := by
  sorry

end OMA.S_mse_2329483
