import Mathlib

/-!
# If p divides a^n then p^n divides a^n

The question asks for a proof that if `p` is prime and `p ∣ a^n` then `p^n ∣ a^n`.
Formalized here: that statement for natural numbers.

Source: https://math.stackexchange.com/questions/1246723
-/

namespace OMA.S_mse_1246723

theorem main : ∀ p a n : ℕ, p.Prime → p ∣ a ^ n → p ^ n ∣ a ^ n := by
  sorry

end OMA.S_mse_1246723
