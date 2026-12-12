import Mathlib

/-!
# a^2 | b^3 does not imply a | b

The question asks to prove or disprove: if `a²` divides `b³` then `a` divides `b`.
Formalized here: the statement fails, i.e. `¬ ∀ a b : ℤ, a ^ 2 ∣ b ^ 3 → a ∣ b` (for `a = 8`, `b = 4`).

Source: https://math.stackexchange.com/questions/1922356
-/

namespace OMA.S_mse_1922356

theorem main : ¬ ∀ a b : ℤ, a ^ 2 ∣ b ^ 3 → a ∣ b := by
  sorry

end OMA.S_mse_1922356
