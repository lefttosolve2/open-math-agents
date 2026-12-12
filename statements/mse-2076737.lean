import Mathlib

/-!
# √(4 + 2√3) - √3 is rational

The question asks to show that `√(4 + 2√3) - √3` is rational.
Formalized here as: there is a rational `q` with `√(4 + 2√3) - √3 = q` (the value is `1`).

Source: https://math.stackexchange.com/questions/2076737
-/

namespace OMA.S_mse_2076737

theorem main : ∃ q : ℚ, Real.sqrt (4 + 2 * Real.sqrt 3) - Real.sqrt 3 = q := by
  sorry

end OMA.S_mse_2076737
