import Mathlib

/-!
# If aᵏ ≡ a (mod p) for all a, then (p − 1) ∣ (k − 1)

The question: `k` is a positive integer and `p` a prime with `aᵏ ≡ a (mod p)` for all positive integers `a`; show `(p − 1) ∣ (k − 1)`. Take a generator `g` of the cyclic group `(ℤ/p)ˣ`, of order `p − 1`; applying the hypothesis to the representative of `g` gives `gᵏ = g`, so `gᵏ⁻¹ = 1` and the order `p − 1` divides `k − 1`.

Source: https://math.stackexchange.com/questions/4660927
-/

namespace OMA.S_mse_4660927

theorem main : ∀ p k : ℕ, p.Prime → 0 < k → (∀ a : ℕ, 0 < a → a ^ k ≡ a [MOD p]) → (p - 1) ∣ (k - 1) := by
  sorry

end OMA.S_mse_4660927
