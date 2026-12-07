import Mathlib

/-!
# If y = (√(1+x) + √(1+2x) + √x)/(√(1+x) − √(1+2x) + √x), then 4y²(1+2x)² = (y − 1)⁴x(x + 1)

The question: with `y = (√(1+x) + √(1+2x) + √x)/(√(1+x) − √(1+2x) + √x)`, prove `4y²(1 + 2x)² = (y − 1)⁴x(x + 1)`. Stated for `x ≥ 0` with nonzero denominator (`x = 0` makes it zero). Writing `a, b, c` for the three roots and `D` for the denominator: `yD = a + b + c`, `(y − 1)D = 2b`, and `(a + b + c)D = (a + c)² − b² = 2ac`; multiplying the claim by `D⁴` reduces both sides to `16x(1 + x)(1 + 2x)²`.

Source: https://math.stackexchange.com/questions/4754577
-/

namespace OMA.S_mse_4754577

theorem main : ∀ x y : ℝ, 0 ≤ x → Real.sqrt (1 + x) - Real.sqrt (1 + 2 * x) + Real.sqrt x ≠ 0 → y = (Real.sqrt (1 + x) + Real.sqrt (1 + 2 * x) + Real.sqrt x) / (Real.sqrt (1 + x) - Real.sqrt (1 + 2 * x) + Real.sqrt x) → 4 * y ^ 2 * (1 + 2 * x) ^ 2 = (y - 1) ^ 4 * x * (x + 1) := by
  sorry

end OMA.S_mse_4754577
