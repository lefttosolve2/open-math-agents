import Mathlib

/-!
# p divides n^p - n

The question asks for a proof that a prime `p` divides `n^p - n`.
Formalized here: for a prime `p` and an integer `n`, `(p : ℤ) ∣ n ^ p - n`.

Source: https://math.stackexchange.com/questions/1331815
-/

namespace OMA.S_mse_1331815

theorem main : ∀ p : ℕ, p.Prime → ∀ n : ℤ, (p : ℤ) ∣ n ^ p - n := by
  sorry

end OMA.S_mse_1331815
