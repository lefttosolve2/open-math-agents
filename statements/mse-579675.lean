import Mathlib

/-!
# {(x, y) : x ≠ y} is open in R^2

The question asks for a proof that `G = {(x, y) : x ≠ y}` is an open subset of `R^2`.
Formalized here: the set of pairs in `ℝ × ℝ` with different coordinates is open.

Source: https://math.stackexchange.com/questions/579675
-/

namespace OMA.S_mse_579675

theorem main : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := by
  sorry

end OMA.S_mse_579675
