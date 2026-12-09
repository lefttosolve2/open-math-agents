import Mathlib

/-!
# min of (1 + 1/x)(1 + m/y) over mx + y = 1 is 81 exactly when m = 4

The question asks for the positive `m` such that the minimum of `(1 + 1/x)(1 + m/y)` over positive reals `x, y` with `mx + y = 1` is `81`.
Formalized here: for `m > 0`, `81` is that minimum (`IsLeast`) if and only if `m = 4`.

Source: https://math.stackexchange.com/questions/902269
-/

namespace OMA.S_mse_902269

theorem main : ∀ m : ℝ, 0 < m → (IsLeast {v : ℝ | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ m * x + y = 1 ∧ v = (1 + 1 / x) * (1 + m / y)} 81 ↔ m = 4) := by
  sorry

end OMA.S_mse_902269
