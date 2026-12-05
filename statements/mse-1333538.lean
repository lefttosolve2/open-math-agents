import Mathlib

/-!
# 4 + xy + yz + zx ≥ 7xyz when x + y + z = 3

The question asks for a proof that for non-negative reals with `x + y + z = 3`, `4 + xy + yz + zx ≥ 7xyz`.
Formalized here: the inequality for real `x, y, z ≥ 0` with `x + y + z = 3`.

Source: https://math.stackexchange.com/questions/1333538
-/

namespace OMA.S_mse_1333538

theorem main : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 3 → 7 * x * y * z ≤ 4 + x * y + y * z + z * x := by
  sorry

end OMA.S_mse_1333538
