import Mathlib

/-!
# sin 20° cos 65° - cos 20° sin 65°

The question asks to prove the value of `sin(20°) cos(65°) - cos(20°) sin(65°)`, which is `sin(-45°) = -√2/2`.
Formalized here: with angles in radians as multiples of `π/180`.

Source: https://math.stackexchange.com/questions/2272182
-/

namespace OMA.S_mse_2272182

theorem main : Real.sin (20 * Real.pi / 180) * Real.cos (65 * Real.pi / 180) - Real.cos (20 * Real.pi / 180) * Real.sin (65 * Real.pi / 180) = -(Real.sqrt 2 / 2) := by
  sorry

end OMA.S_mse_2272182
