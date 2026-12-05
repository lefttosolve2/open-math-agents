import Mathlib

/-!
# If α² + aα + b + 1 = 0 with b ≠ −1, then a² + b² is composite

The question asks: let `α, a, b` be integers with `b ≠ −1` such that `α` satisfies `x² + ax + b + 1 = 0`; prove that `a² + b²` must be composite.
Formalized here with composite meaning a product of two integers each greater than `1`.

Source: https://math.stackexchange.com/questions/2451572
-/

namespace OMA.S_mse_2451572

theorem main : ∀ α a b : ℤ, b ≠ -1 → α ^ 2 + a * α + b + 1 = 0 → ∃ m n : ℤ, 1 < m ∧ 1 < n ∧ a ^ 2 + b ^ 2 = m * n := by
  sorry

end OMA.S_mse_2451572
