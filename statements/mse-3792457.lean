import Mathlib

/-!
# For an odd prime p and nonzero a mod p, a^2 is not a primitive root

The question asks: prove or disprove that if `p` is an odd prime and `α ∈ (ℤ/pℤ)^*`, then `α^2` is not a primitive root modulo `p`.
It is true. Formalized here as: for a prime `p ≠ 2` and nonzero `α : ZMod p`, the multiplicative order of `α^2` is not `p - 1`.

Source: https://math.stackexchange.com/questions/3792457
-/

namespace OMA.S_mse_3792457

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ α : ZMod p, α ≠ 0 → orderOf (α ^ 2) ≠ p - 1 := by
  sorry

end OMA.S_mse_3792457
