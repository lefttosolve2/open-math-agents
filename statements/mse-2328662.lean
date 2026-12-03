import Mathlib

/-!
# Minimal value of the sum of |x - n| for n = 1..8

The question asks for the minimal value of `∑_{n=1}^{8} |x - n|`.
Formalized here: the set of values over real `x` has least element `16`.

Source: https://math.stackexchange.com/questions/2328662
-/

namespace OMA.S_mse_2328662

theorem main : IsLeast {s : ℝ | ∃ x : ℝ, s = |x - 1| + |x - 2| + |x - 3| + |x - 4| + |x - 5| + |x - 6| + |x - 7| + |x - 8|} 16 := by
  sorry

end OMA.S_mse_2328662
