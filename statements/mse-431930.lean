import Mathlib

/-!
# A composite number n > 1 has a prime factor at most sqrt(n)

The question asks for a proof that if `n > 1` is not prime then it has a prime factor `≤ √n`.
Formalized here: for a natural number `n > 1` that is not prime, there is a prime `p` with `p ∣ n` and `p ^ 2 ≤ n`.

Source: https://math.stackexchange.com/questions/431930
-/

namespace OMA.S_mse_431930

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ^ 2 ≤ n := by
  sorry

end OMA.S_mse_431930
