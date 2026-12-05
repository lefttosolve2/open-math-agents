import Mathlib

/-!
# The primes with 100^p ≡ 1 (mod p) are 3 and 11

The question asks for all primes `p` with `100^p ≡ 1 (mod p)`. By Fermat `100^p ≡ 100`, so `p ∣ 99`; the answer is `p = 3` and `p = 11`.

Source: https://math.stackexchange.com/questions/3191893
-/

namespace OMA.S_mse_3191893

theorem main : ∀ p : ℕ, p.Prime → (100 ^ p ≡ 1 [MOD p] ↔ p = 3 ∨ p = 11) := by
  sorry

end OMA.S_mse_3191893
