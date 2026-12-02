import Mathlib

/-!
# A number a with a² irrational and a⁴ rational

The question asks whether there is a number `a` such that `a²` is irrational but `a⁴` is rational.
Formalized here for real `a`: yes.

Source: https://math.stackexchange.com/questions/290322
-/

namespace OMA.S_mse_290322

theorem main : ∃ a : ℝ, Irrational (a ^ 2) ∧ ∃ q : ℚ, a ^ 4 = q := by
  sorry

end OMA.S_mse_290322
