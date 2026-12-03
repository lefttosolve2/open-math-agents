import Mathlib

/-!
# Is ∛(√5 + 2) + ∛(√5 - 2) rational?

The question asks whether `x = ∛(√5+2) + ∛(√5-2)` is rational or irrational. It equals `√5`, so it is irrational.
Formalized here: real `u, v` with `u^3 = √5 + 2` and `v^3 = √5 - 2` have an irrational sum.

Source: https://math.stackexchange.com/questions/2958501
-/

namespace OMA.S_mse_2958501

theorem main : ∀ u v : ℝ, u ^ 3 = Real.sqrt 5 + 2 → v ^ 3 = Real.sqrt 5 - 2 → Irrational (u + v) := by
  sorry

end OMA.S_mse_2958501
