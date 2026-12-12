import Mathlib

/-!
# p odd prime with (p² − 1)/8 odd ⟹ p ≡ 3 or 5 (mod 8)

The question: if `(p² − 1)/8` is an odd number and `p` is an odd prime, what is `p mod 8`? Answer: `p ≡ 3` or `p ≡ 5 (mod 8)`.

Source: https://math.stackexchange.com/questions/3659559
-/

namespace OMA.S_mse_3659559

theorem main : ∀ p : ℕ, p.Prime → Odd p → Odd ((p ^ 2 - 1) / 8) → p % 8 = 3 ∨ p % 8 = 5 := by
  sorry

end OMA.S_mse_3659559
