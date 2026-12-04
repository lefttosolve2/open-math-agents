import Mathlib

/-!
# For a prime p > 3, p! and (p - 1)! - 1 are coprime

The question asks: if `p` is a prime with `p > 3`, show that `p!` and `(p - 1)! - 1` are relatively prime.

Source: https://math.stackexchange.com/questions/591163
-/

namespace OMA.S_mse_591163

theorem main : ∀ p : ℕ, p.Prime → 3 < p → Nat.Coprime (Nat.factorial p) (Nat.factorial (p - 1) - 1) := by
  sorry

end OMA.S_mse_591163
