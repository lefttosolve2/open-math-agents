import Mathlib

/-!
# For b > 1 and any a there is n with a < b^n

The question asks for a proof that for natural numbers `a, b` with `b > 1` there is `n` with `a < b^n`.
Formalized here: that statement for natural numbers.

Source: https://math.stackexchange.com/questions/2532117
-/

namespace OMA.S_mse_2532117

theorem main : ∀ a b : ℕ, 1 < b → ∃ n : ℕ, a < b ^ n := by
  sorry

end OMA.S_mse_2532117
