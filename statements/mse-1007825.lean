import Mathlib

/-!
# If p is prime and p | k^n then p^n | k^n

The question asks to prove that if `p` is a prime and `p ∣ k^n`, then `p^n ∣ k^n`.
Formalized here for natural `p, k, n`.

Source: https://math.stackexchange.com/questions/1007825
-/

namespace OMA.S_mse_1007825

theorem main : ∀ p k n : ℕ, p.Prime → p ∣ k ^ n → p ^ n ∣ k ^ n := by
  sorry

end OMA.S_mse_1007825
