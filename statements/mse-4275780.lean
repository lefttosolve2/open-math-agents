import Mathlib

/-!
# If 0 < a < b and 0 < c < d then (c+a)/(d+a) < (c+b)/(d+b)

The question asks to prove `(c+a)/(d+a) < (c+b)/(d+b)` from `0 < a < b` and `0 < c < d`.
Formalized here for real numbers.

Source: https://math.stackexchange.com/questions/4275780
-/

namespace OMA.S_mse_4275780

theorem main : ∀ a b c d : ℝ, 0 < a → a < b → 0 < c → c < d → (c + a) / (d + a) < (c + b) / (d + b) := by
  sorry

end OMA.S_mse_4275780
