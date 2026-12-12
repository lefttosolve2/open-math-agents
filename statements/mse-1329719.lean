import Mathlib

/-!
# No monic integer cubic with constant term −1 has the golden ratio as its only real root

The question: is there a cubic `x³ + ax² + bx − 1` with integer `a`, `b` whose only real root is the golden ratio `φ = (1 + √5)/2`? Stated as the answer no: whenever `φ` is a root, the cubic has another real root. From `φ² = φ + 1`, `φ³ + aφ² + bφ − 1 = (2 + a + b)φ + a`, so `φ` irrational forces `2 + a + b = 0` and `a = 0`; then the cubic is `x³ − 2x − 1`, which also vanishes at `x = −1`.

Source: https://math.stackexchange.com/questions/1329719
-/

namespace OMA.S_mse_1329719

theorem main : ∀ a b : ℤ, Real.goldenRatio ^ 3 + a * Real.goldenRatio ^ 2 + b * Real.goldenRatio - 1 = 0 → ∃ x : ℝ, x ≠ Real.goldenRatio ∧ x ^ 3 + a * x ^ 2 + b * x - 1 = 0 := by
  sorry

end OMA.S_mse_1329719
