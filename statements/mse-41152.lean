import Mathlib

/-!
# √(x + 5) = x − 1 has the single real solution x = 4

The question: solving `√(x + 5) = x − 1` by squaring gives `(x − 4)(x + 1) = 0`, but `x = −1` fails in the original equation; why? Stated over the reals: `√(x + 5) = x − 1` holds exactly when `x = 4`. A solution has `x − 1 = √(x + 5) ≥ 0`, which rules out the root `−1` of the squared equation.

Source: https://math.stackexchange.com/questions/41152
-/

namespace OMA.S_mse_41152

theorem main : ∀ x : ℝ, Real.sqrt (x + 5) = x - 1 ↔ x = 4 := by
  sorry

end OMA.S_mse_41152
