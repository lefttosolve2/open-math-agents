import Mathlib

/-!
# a^(log_c b) = b^(log_c a)

The question asks to show `a^(log_c b) = b^(log_c a)`.
Formalized here for positive real `a b`, and a base `c > 0`, `c ≠ 1`.

Source: https://math.stackexchange.com/questions/1335989
-/

namespace OMA.S_mse_1335989

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → c ≠ 1 → a ^ (Real.logb c b) = b ^ (Real.logb c a) := by
  sorry

end OMA.S_mse_1335989
