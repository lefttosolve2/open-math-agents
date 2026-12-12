import Mathlib

/-!
# No distinct naturals with a^3 + b^3 = c^3 + d^3 and a + b = c + d

The question asks to show that there do not exist distinct natural numbers `a, b, c, d` with `a^3 + b^3 = c^3 + d^3` and `a + b = c + d`.
Formalized here with "distinct" as pairwise distinct.

Source: https://math.stackexchange.com/questions/3611246
-/

namespace OMA.S_mse_3611246

theorem main : ¬ ∃ a b c d : ℕ, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 ∧ a + b = c + d := by
  sorry

end OMA.S_mse_3611246
