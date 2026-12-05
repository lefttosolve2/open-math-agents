import Mathlib

/-!
# An odd prime dividing n⁴ + 1 is 1 mod 8

The question asks to prove that if `p` is an odd prime that divides a number of the form `n⁴ + 1`, then `p ≡ 1 (mod 8)`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/33392
-/

namespace OMA.S_mse_33392

theorem main : ∀ p n : ℕ, p.Prime → p ≠ 2 → p ∣ n ^ 4 + 1 → p % 8 = 1 := by
  sorry

end OMA.S_mse_33392
