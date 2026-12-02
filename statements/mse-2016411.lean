import Mathlib

/-!
# log_a(bc) + log_b(ac) + log_c(ab) ≥ 6

The question asks to show `log_a(bc) + log_b(ac) + log_c(ab) ≥ 6`.
Formalized here for real `a, b, c > 1`.

Source: https://math.stackexchange.com/questions/2016411
-/

namespace OMA.S_mse_2016411

theorem main : ∀ a b c : ℝ, 1 < a → 1 < b → 1 < c → Real.logb a (b * c) + Real.logb b (a * c) + Real.logb c (a * b) ≥ 6 := by
  sorry

end OMA.S_mse_2016411
