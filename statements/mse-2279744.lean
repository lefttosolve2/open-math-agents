import Mathlib

/-!
# The only primes p, q with p^2 - 2q^2 = 1 are p = 3, q = 2

The question asks for all prime numbers `p` and `q` such that `p^2 - 2q^2 = 1`. The only pair is `(p, q) = (3, 2)`.

Source: https://math.stackexchange.com/questions/2279744
-/

namespace OMA.S_mse_2279744

theorem main : {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ^ 2 - 2 * pq.2 ^ 2 = 1} = {(3, 2)} := by
  sorry

end OMA.S_mse_2279744
