import Mathlib

/-!
# 1 + 2020^y is never a perfect square for integer y

The question asks to show that `1 + 2020^y` is not a perfect square for `y ∈ ℤ`.
Formalized here with the power read in ℚ (so negative `y` is allowed): there is no integer `m` with `m² = 1 + 2020^y`.

Source: https://math.stackexchange.com/questions/3565690
-/

namespace OMA.S_mse_3565690

theorem main : ∀ y : ℤ, ¬ ∃ m : ℤ, (m : ℚ) ^ 2 = 1 + (2020 : ℚ) ^ y := by
  sorry

end OMA.S_mse_3565690
