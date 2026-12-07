import Mathlib

/-!
# The chord of y = x² through x = p and x = q meets the y-axis at −pq

The question: check a proof that the line through two points `A, B` of the parabola `y = x²` (with `A_x < B_x`) has `y`-intercept `−A_x B_x`. Stated for any `p ≠ q`, with the line `y = mx + k` through `(p, p²)` and `(q, q²)`. Subtracting gives `(p − q)(m − p − q) = 0`, so `m = p + q` and `k = p² − (p + q)p = −pq`.

Source: https://math.stackexchange.com/questions/1592062
-/

namespace OMA.S_mse_1592062

theorem main : ∀ p q m k : ℝ, p ≠ q → p ^ 2 = m * p + k → q ^ 2 = m * q + k → k = -(p * q) := by
  sorry

end OMA.S_mse_1592062
