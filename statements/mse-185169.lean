import Mathlib

/-!
# x(1-y) + y(1-z) + z(1-x) < 1 for 0 < x, y, z < 1

The question asks for a proof that `x(1-y) + y(1-z) + z(1-x) < 1` when `0 < x, y, z < 1`.
Formalized here: the inequality for reals `x y z` strictly between `0` and `1`.

Source: https://math.stackexchange.com/questions/185169
-/

namespace OMA.S_mse_185169

theorem main : ∀ x y z : ℝ, 0 < x → x < 1 → 0 < y → y < 1 → 0 < z → z < 1 →
    x * (1 - y) + y * (1 - z) + z * (1 - x) < 1 := by
  sorry

end OMA.S_mse_185169
