import Mathlib

/-!
# A product of the first primes plus one is not always prime

The question asks whether `p_1 p_2 ... p_i + 1` is always prime, where `p_1, p_2, ...` are the primes in increasing order.
Formalized here: the claim is false; with `primorial n` the product of the primes up to `n`, it is not true that
`primorial p + 1` is prime for every prime `p` (the case `p = 13` gives `30031 = 59 * 509`).

Source: https://math.stackexchange.com/questions/720433
-/

namespace OMA.S_mse_720433

theorem main : ¬ ∀ p : ℕ, p.Prime → (primorial p + 1).Prime := by
  sorry

end OMA.S_mse_720433
