import Mathlib

/-!
# cos(π/5) = (1 + √5)/4

The question asks for a clean way to find `cos(π/5)`.
Formalized here: `cos (π/5) = (1 + √5)/4`.

Source: https://math.stackexchange.com/questions/2811476
-/

namespace OMA.S_mse_2811476

theorem main : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
  sorry

end OMA.S_mse_2811476
