import Mathlib

/-!
# If p is prime then p^4 + 4 is not prime

The question asks for a proof that if `p` is prime then `p^4 + 4` cannot be prime.
Formalized here: that statement (use `p^4 + 4 = (p^2 + 2p + 2)(p^2 - 2p + 2)`).

Source: https://math.stackexchange.com/questions/876435
-/

namespace OMA.S_mse_876435

theorem main : ∀ p : ℕ, p.Prime → ¬ (p ^ 4 + 4).Prime := by
  sorry

end OMA.S_mse_876435
