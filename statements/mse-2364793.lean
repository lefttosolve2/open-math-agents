import Mathlib

/-!
# (-1 + sqrt(3) i)/2 is a cube root of 1

The question asks to show that `(-1 + √3 i)/2` is a cube root of `1`.
Formalized here in `ℂ`: `((-1 + √3 · I)/2)^3 = 1`.

Source: https://math.stackexchange.com/questions/2364793
-/

namespace OMA.S_mse_2364793

theorem main : ((-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 3 = 1 := by
  sorry

end OMA.S_mse_2364793
