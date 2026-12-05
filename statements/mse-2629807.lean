import Mathlib

/-!
# x^2 + y^2 = 7,000,000 has no integer solutions

The question asks to prove there are no integers `x, y` with `x^2 + y^2 = 7,000,000`. If `7 ∣ x^2 + y^2` then `7 ∣ x` and `7 ∣ y`, so `49` would divide `7,000,000`, which it does not.

Source: https://math.stackexchange.com/questions/2629807
-/

namespace OMA.S_mse_2629807

theorem main : ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = 7000000 := by
  sorry

end OMA.S_mse_2629807
