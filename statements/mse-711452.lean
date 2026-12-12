import Mathlib

/-!
# If p is prime and p | a^n then p^n | a^n

The question asks for a proof that if `p` is prime and `p ∣ a^n` then `p^n ∣ a^n`.
Formalized here: for natural numbers `p a n` with `p` prime and `p ∣ a ^ n`, `p ^ n ∣ a ^ n`.

Source: https://math.stackexchange.com/questions/711452
-/

namespace OMA.S_mse_711452

theorem main : ∀ p a n : ℕ, p.Prime → p ∣ a ^ n → p ^ n ∣ a ^ n := by
  sorry

end OMA.S_mse_711452
