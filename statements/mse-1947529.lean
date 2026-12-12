import Mathlib

/-!
# p^4 ≡ 1 (mod 240) for every prime p >= 7

The question asks to prove that if `p ≥ 7` is a prime number, then `p^4 ≡ 1 (mod 240)`.

Source: https://math.stackexchange.com/questions/1947529
-/

namespace OMA.S_mse_1947529

theorem main : ∀ p : ℕ, p.Prime → 7 ≤ p → p ^ 4 ≡ 1 [MOD 240] := by
  sorry

end OMA.S_mse_1947529
