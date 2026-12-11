import Mathlib

/-!
# The only prime p with (p+7)/2 and (p²+7)/2 both squares is 11

The question asks for the primes `p` such that `(p + 7)/2` and `(p² + 7)/2` are both perfect squares; the answer is `p = 11` only.
Formalized here for a prime `p` (with the halves written as `p + 7 = 2a²` and `p² + 7 = 2b²` for naturals `a, b`): both hold if and only if `p = 11`.

Source: https://math.stackexchange.com/questions/4691092
-/

namespace OMA.S_mse_4691092

theorem main : ∀ p : ℕ, p.Prime → ((∃ a : ℕ, p + 7 = 2 * a ^ 2) ∧ (∃ b : ℕ, p ^ 2 + 7 = 2 * b ^ 2) ↔ p = 11) := by
  sorry

end OMA.S_mse_4691092
