import Mathlib

/-!
# y/(x - z) = (x + y)/z = x/y forces x : y : z = 4 : 2 : 3

The question asks for the ratio `x : y : z` given `y/(x - z) = (x + y)/z = x/y`.
Formalized here over `ℝ`, with all three denominators nonzero: then `x : y : z = 4 : 2 : 3`, i.e. `(x, y, z) = (4k, 2k, 3k)` for some `k`.

Source: https://math.stackexchange.com/questions/1528191
-/

namespace OMA.S_mse_1528191

theorem main : ∀ x y z : ℝ, y ≠ 0 → z ≠ 0 → x - z ≠ 0 → y / (x - z) = (x + y) / z → (x + y) / z = x / y → ∃ k : ℝ, x = 4 * k ∧ y = 2 * k ∧ z = 3 * k := by
  sorry

end OMA.S_mse_1528191
