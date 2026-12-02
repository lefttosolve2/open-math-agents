import Mathlib

/-!
# (1+x)(1+y)(1+z) ≥ 8(1-x)(1-y)(1-z) when x + y + z = 1

The question asks to prove `(1+x)(1+y)(1+z) ≥ 8(1-x)(1-y)(1-z)` for positive reals with `x + y + z = 1`.
Formalized here for real `x y z`.

Source: https://math.stackexchange.com/questions/425134
-/

namespace OMA.S_mse_425134

theorem main : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z = 1 → (1 + x) * (1 + y) * (1 + z) ≥ 8 * ((1 - x) * (1 - y) * (1 - z)) := by
  sorry

end OMA.S_mse_425134
