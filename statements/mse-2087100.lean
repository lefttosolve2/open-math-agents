import Mathlib

/-!
# Is zero to the power of an imaginary number still zero?

The question asks whether `0^i` is `0`.
Formalized here: with complex powers, `0 ^ i = 0`.

Source: https://math.stackexchange.com/questions/2087100
-/

namespace OMA.S_mse_2087100

theorem main : (0 : ℂ) ^ Complex.I = 0 := by
  sorry

end OMA.S_mse_2087100
