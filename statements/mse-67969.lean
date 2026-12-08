import Mathlib

/-!
# All integer solutions of 100x − 23y = −19

The question: find the integer solutions of the linear Diophantine equation `100x − 23y = −19`. They are exactly `x = 12 + 23t`, `y = 53 + 100t` for integer `t`: `(12, 53)` is a particular solution and `gcd(100, 23) = 1`.

Source: https://math.stackexchange.com/questions/67969
-/

namespace OMA.S_mse_67969

theorem main : ∀ x y : ℤ, 100 * x - 23 * y = -19 ↔ ∃ t : ℤ, x = 12 + 23 * t ∧ y = 53 + 100 * t := by
  sorry

end OMA.S_mse_67969
