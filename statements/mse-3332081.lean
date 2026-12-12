import Mathlib

/-!
# For composite n, (n − 1)! + 1 is not a power of n

The question asks: if `n` is composite, prove that `(n − 1)! + 1` is not a power of `n`.
Formalized here for natural `n > 1` that is not prime, and powers `nᵏ` with natural `k`.

Source: https://math.stackexchange.com/questions/3332081
-/

namespace OMA.S_mse_3332081

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → ∀ k : ℕ, Nat.factorial (n - 1) + 1 ≠ n ^ k := by
  sorry

end OMA.S_mse_3332081
