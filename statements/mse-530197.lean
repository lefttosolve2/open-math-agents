import Mathlib

/-!
# An integer a > 2 cannot divide both b and b + 1

The question asks to prove that for all integers `a > 2`, `a ∤ b` or `a ∤ b + 1`.

Source: https://math.stackexchange.com/questions/530197
-/

namespace OMA.S_mse_530197

theorem main : ∀ a b : ℤ, 2 < a → ¬ a ∣ b ∨ ¬ a ∣ b + 1 := by
  sorry

end OMA.S_mse_530197
