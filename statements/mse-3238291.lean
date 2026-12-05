import Mathlib

/-!
# a, b ≥ 2 implies ab ≥ a + b

The question asks for a proof that if `a, b ≥ 2` then `ab ≥ a + b`.
Formalized here: for real `a, b`.

Source: https://math.stackexchange.com/questions/3238291
-/

namespace OMA.S_mse_3238291

theorem main : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b → a + b ≤ a * b := by
  sorry

end OMA.S_mse_3238291
