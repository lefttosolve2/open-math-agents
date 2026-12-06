import Mathlib

/-!
# ℚ \ {−1/2} is a group under x ∗ y = 2xy + x + y

The question: `G` is the set of rationals `x ≠ −1/2`, with `x ∗ y = 2xy + x + y`; show `G` is a group. Stated as the four group laws: closure (`2xy + x + y + 1/2 = (2x + 1)(2y + 1)/2 ≠ 0`), associativity, the identity `0 ∈ G`, and the inverse `−x/(2x + 1) ∈ G`.

Source: https://math.stackexchange.com/questions/1778265
-/

namespace OMA.S_mse_1778265

theorem main : (∀ x y : ℚ, x ≠ -1 / 2 → y ≠ -1 / 2 → 2 * x * y + x + y ≠ -1 / 2) ∧ (∀ x y z : ℚ, 2 * (2 * x * y + x + y) * z + (2 * x * y + x + y) + z = 2 * x * (2 * y * z + y + z) + x + (2 * y * z + y + z)) ∧ ((0 : ℚ) ≠ -1 / 2 ∧ ∀ x : ℚ, 2 * x * 0 + x + 0 = x ∧ 2 * 0 * x + 0 + x = x) ∧ (∀ x : ℚ, x ≠ -1 / 2 → ∃ y : ℚ, y ≠ -1 / 2 ∧ 2 * x * y + x + y = 0 ∧ 2 * y * x + y + x = 0) := by
  sorry

end OMA.S_mse_1778265
