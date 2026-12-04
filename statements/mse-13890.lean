import Mathlib

/-!
# The tens digit of every power of 3 is even

The question asks to prove that in every power of 3 with natural exponent, the tens digit is even.
Formalized here as `Even (3^n / 10 % 10)` for every natural `n`.

Source: https://math.stackexchange.com/questions/13890
-/

namespace OMA.S_mse_13890

theorem main : ∀ n : ℕ, Even (3 ^ n / 10 % 10) := by
  sorry

end OMA.S_mse_13890
