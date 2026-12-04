import Mathlib

/-!
# Every odd integer is the difference of two squares

The question asks to prove that every odd integer is the difference of two squares.
Formalized here over the integers.

Source: https://math.stackexchange.com/questions/263101
-/

namespace OMA.S_mse_263101

theorem main : ∀ n : ℤ, Odd n → ∃ a b : ℤ, n = a ^ 2 - b ^ 2 := by
  sorry

end OMA.S_mse_263101
