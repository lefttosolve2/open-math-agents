import Mathlib

/-!
# x^2 ≡ 1 mod p^n has only the solutions x ≡ ±1

The question asks to show that for an odd prime `p` and `n ∈ ℕ`, the only solutions of `x^2 ≡ 1 (mod p^n)` are `x ≡ ±1 (mod p^n)`.

Source: https://math.stackexchange.com/questions/2763989
-/

namespace OMA.S_mse_2763989

theorem main : ∀ (p n : ℕ) (x : ℤ), p.Prime → p ≠ 2 → x ^ 2 ≡ 1 [ZMOD (p : ℤ) ^ n] → x ≡ 1 [ZMOD (p : ℤ) ^ n] ∨ x ≡ -1 [ZMOD (p : ℤ) ^ n] := by
  sorry

end OMA.S_mse_2763989
