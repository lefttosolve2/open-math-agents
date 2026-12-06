import Mathlib

/-!
# Three points with distinct x-coordinates lie on exactly one y = ax² + bx + c

The question: prove there is always a unique parabola `y = ax² + bx + c` through three points `P_i = (p_i, q_i)`. Stated for points with distinct `p_i` (otherwise no such graph exists), as unique existence of the coefficient triple `(a, b, c)`; collinear points give `a = 0`. Existence by Lagrange interpolation; uniqueness because a nonzero polynomial of degree at most `2` has at most two roots, done here by subtracting the equations pairwise.

Source: https://math.stackexchange.com/questions/1415370
-/

namespace OMA.S_mse_1415370

theorem main : ∀ p1 p2 p3 q1 q2 q3 : ℝ, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 → ∃! abc : ℝ × ℝ × ℝ, q1 = abc.1 * p1 ^ 2 + abc.2.1 * p1 + abc.2.2 ∧ q2 = abc.1 * p2 ^ 2 + abc.2.1 * p2 + abc.2.2 ∧ q3 = abc.1 * p3 ^ 2 + abc.2.1 * p3 + abc.2.2 := by
  sorry

end OMA.S_mse_1415370
