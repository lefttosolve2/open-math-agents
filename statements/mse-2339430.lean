import Mathlib

/-!
# Squares of 0, ..., (p-1)/2 are distinct mod p

The question asks: if `p` is an odd prime and `a, b` are integers with `0 ≤ a < b ≤ (p - 1)/2`, then `a^2 ≢ b^2 (mod p)`.

Source: https://math.stackexchange.com/questions/2339430
-/

namespace OMA.S_mse_2339430

theorem main : ∀ (p : ℕ) (a b : ℤ), p.Prime → p ≠ 2 → 0 ≤ a → a < b → b ≤ ((p : ℤ) - 1) / 2 → ¬ a ^ 2 ≡ b ^ 2 [ZMOD p] := by
  sorry

end OMA.S_mse_2339430
