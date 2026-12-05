import Mathlib

/-!
# (p − 1)! ≡ p − 1 (mod p(p − 1)) for a prime p

The question asks how to prove `(p − 1)! ≡ p − 1 (mod p(p − 1))`.
Formalized here for every prime `p`.

Source: https://math.stackexchange.com/questions/352275
-/

namespace OMA.S_mse_352275

theorem main : ∀ p : ℕ, p.Prime → (p - 1).factorial ≡ p - 1 [MOD p * (p - 1)] := by
  sorry

end OMA.S_mse_352275
