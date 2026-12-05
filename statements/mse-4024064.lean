import Mathlib

/-!
# Two open discs have empty intersection

The question asks for an algebraic proof that the discs `(a-4)^2 + (b-1)^2 < 4` and `(a-1)^2 + (b-5)^2 < 4` do not intersect.
Formalized here: no real `(a, b)` satisfies both inequalities.

Source: https://math.stackexchange.com/questions/4024064
-/

namespace OMA.S_mse_4024064

theorem main : ∀ a b : ℝ, ¬ ((a - 4) ^ 2 + (b - 1) ^ 2 < 4 ∧ (a - 1) ^ 2 + (b - 5) ^ 2 < 4) := by
  sorry

end OMA.S_mse_4024064
