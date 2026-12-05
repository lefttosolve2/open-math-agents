import Mathlib

/-!
# (p − 1)² divides (p − 1)! for a prime p > 5

The question asks how to prove that `(p − 1)² ∣ (p − 1)!` when `p` is a prime number and `p > 5`.

Source: https://math.stackexchange.com/questions/966727
-/

namespace OMA.S_mse_966727

theorem main : ∀ p : ℕ, p.Prime → 5 < p → (p - 1) ^ 2 ∣ Nat.factorial (p - 1) := by
  sorry

end OMA.S_mse_966727
