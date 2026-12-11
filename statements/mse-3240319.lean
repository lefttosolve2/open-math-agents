import Mathlib

/-!
# If p is prime, p | ab and 0 < a < p, then p ≤ b

The question asks: if `p` is prime, `p ∣ ab` where `a` and `b` are positive integers, and `a < p`, then `p ≤ b`.

Source: https://math.stackexchange.com/questions/3240319
-/

namespace OMA.S_mse_3240319

theorem main : ∀ p a b : ℕ, p.Prime → 0 < a → 0 < b → p ∣ a * b → a < p → p ≤ b := by
  sorry

end OMA.S_mse_3240319
