import Mathlib

/-!
# Every prime divisor p of 2^64 + 1 satisfies p ≡ 1 (mod 128)

The question asks to show that if `p` is a prime with `p ∣ 2^64 + 1`, then `p ≡ 1 (mod 128)`.

Source: https://math.stackexchange.com/questions/2792268
-/

namespace OMA.S_mse_2792268

theorem main : ∀ p : ℕ, p.Prime → p ∣ 2 ^ 64 + 1 → p % 128 = 1 := by
  sorry

end OMA.S_mse_2792268
