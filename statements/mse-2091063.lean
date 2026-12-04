import Mathlib

/-!
# x^x y^y z^z >= 1 when x + y + z = 3

The question asks to prove `x^x y^y z^z ≥ 1` for positive reals `x, y, z` with `x + y + z = 3`.
Formalized here with real powers (`Real.rpow`).

Source: https://math.stackexchange.com/questions/2091063
-/

namespace OMA.S_mse_2091063

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 3 → 1 ≤ x ^ x * y ^ y * z ^ z := by
  sorry

end OMA.S_mse_2091063
