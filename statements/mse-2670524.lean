import Mathlib

/-!
# p² ≡ 1 (mod 24) for a prime p > 3

The question asks for a proof that if `p > 3` is prime then `p² ≡ 1 (mod 24)`.
Formalized here: for a prime `p > 3`, `p ^ 2 % 24 = 1`.

Source: https://math.stackexchange.com/questions/2670524
-/

namespace OMA.S_mse_2670524

theorem main : ∀ p : ℕ, p.Prime → 3 < p → p ^ 2 % 24 = 1 := by
  sorry

end OMA.S_mse_2670524
