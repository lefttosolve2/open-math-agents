import Mathlib

/-!
# If 3 ∣ ab(a + b) + 2 then 9 ∣ ab(a + b) + 2

The question asks: given integers `a` and `b` with `3 ∣ ab(a + b) + 2`, prove that `9 ∣ ab(a + b) + 2`.

Source: https://math.stackexchange.com/questions/3252876
-/

namespace OMA.S_mse_3252876

theorem main : ∀ a b : ℤ, (3 : ℤ) ∣ a * b * (a + b) + 2 → (9 : ℤ) ∣ a * b * (a + b) + 2 := by
  sorry

end OMA.S_mse_3252876
