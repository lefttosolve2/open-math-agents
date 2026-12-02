import Mathlib

/-!
# Intersection of the intervals (-1/n, 1/n)

The question asks for the intersection over all natural numbers `n` of the open intervals `(-1/n, 1/n)`, and whether it is `{0}` or empty.
Formalized here: the intersection over `n : ℕ` of `Set.Ioo (-(1/(n+1))) (1/(n+1))` is `{0}` (index shifted by one so that `n+1 ≥ 1`).

Source: https://math.stackexchange.com/questions/1911463
-/

namespace OMA.S_mse_1911463

theorem main : ⋂ n : ℕ, Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) = ({0} : Set ℝ) := by
  sorry

end OMA.S_mse_1911463
