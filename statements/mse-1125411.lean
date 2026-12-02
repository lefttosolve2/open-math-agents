import Mathlib

/-!
# If p is prime then p divides 2^p - 2

The question asks how to prove that if `p` is prime then `p` divides `2^p - 2`.
Formalized here: for every prime `p`, `(p : ℤ) ∣ 2 ^ p - 2`.

Source: https://math.stackexchange.com/questions/1125411
-/

namespace OMA.S_mse_1125411

theorem main : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 ^ p - 2 := by
  sorry

end OMA.S_mse_1125411
