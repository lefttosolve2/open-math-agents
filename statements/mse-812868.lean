import Mathlib

/-!
# A system of equations implies q^3 + pq + q = 0

The question asks to prove that `x1 + x2 + x3 = 0`, `x1 x2 + x2 x3 + x3 x1 = p`, `x1 x2 x3 = -q` and `x1 = 1/x2 + 1/x3` imply `q^3 + pq + q = 0`.
Formalized here over the reals, with `x2, x3 ≠ 0` so that the last equation is defined.

Source: https://math.stackexchange.com/questions/812868
-/

namespace OMA.S_mse_812868

theorem main : ∀ x1 x2 x3 p q : ℝ, x2 ≠ 0 → x3 ≠ 0 → x1 + x2 + x3 = 0 → x1 * x2 + x2 * x3 + x3 * x1 = p → x1 * x2 * x3 = -q → x1 = 1 / x2 + 1 / x3 → q ^ 3 + p * q + q = 0 := by
  sorry

end OMA.S_mse_812868
