import Mathlib

/-!
# If a^k ≡ a (mod p) for all a then p - 1 divides k - 1

The question asks: let `p` be a prime and `k` a positive integer such that `a^k ≡ a (mod p)` for all integers `a`; prove that `p - 1` divides `k - 1`.
Formalized here for natural `p` and `k > 0`, with `k - 1` and `p - 1` in `ℕ`.

Source: https://math.stackexchange.com/questions/1729727
-/

namespace OMA.S_mse_1729727

theorem main : ∀ p k : ℕ, p.Prime → 0 < k → (∀ a : ℤ, a ^ k ≡ a [ZMOD p]) → (p - 1) ∣ (k - 1) := by
  sorry

end OMA.S_mse_1729727
