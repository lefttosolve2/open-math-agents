import Mathlib

/-!
# m + 3 and m^2 + 3m + 3 are not both perfect cubes

The question asks to show that `m + 3` and `m^2 + 3m + 3` cannot both be perfect cubes. Formalized for natural numbers `m` (over the integers `m = -2` gives `1` and `1`). The product is `(m + 2)^3 + 1`, which lies strictly between `(m + 2)^3` and `(m + 3)^3`.

Source: https://math.stackexchange.com/questions/1190931
-/

namespace OMA.S_mse_1190931

theorem main : ∀ m : ℕ, ¬ ((∃ a : ℕ, m + 3 = a ^ 3) ∧ (∃ b : ℕ, m ^ 2 + 3 * m + 3 = b ^ 3)) := by
  sorry

end OMA.S_mse_1190931
