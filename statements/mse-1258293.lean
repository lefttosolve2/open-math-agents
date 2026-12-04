import Mathlib

/-!
# In a, a + b, a + 2b, ... with p not dividing b, every p-th term is divisible by p

The question asks: if `p` is a prime and `p ∤ b`, prove that in the arithmetic progression `a, a+b, a+2b, …` every `p`th term is divisible by `p`.
Formalized here for integers `a, b` and the terms `a + n b` (`n ∈ ℕ`): there is a residue `r < p` such that `p ∣ a + n b` exactly when `n ≡ r (mod p)`.

Source: https://math.stackexchange.com/questions/1258293
-/

namespace OMA.S_mse_1258293

theorem main : ∀ (p : ℕ) (a b : ℤ), p.Prime → ¬ (p : ℤ) ∣ b → ∃ r < p, ∀ n : ℕ, ((p : ℤ) ∣ a + n * b ↔ n % p = r) := by
  sorry

end OMA.S_mse_1258293
