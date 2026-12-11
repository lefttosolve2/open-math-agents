import Mathlib

/-!
# ad = bc ⟹ a + b + c + d is not prime

The question (Iran 1996/97) asks: `a, b, c, d` are positive integers such that `ad = bc`; prove that `n = a + b + c + d` cannot be prime.

Source: https://math.stackexchange.com/questions/2813589
-/

namespace OMA.S_mse_2813589

theorem main : ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → a * d = b * c → ¬ (a + b + c + d).Prime := by
  sorry

end OMA.S_mse_2813589
