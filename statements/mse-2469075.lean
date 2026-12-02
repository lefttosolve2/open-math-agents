import Mathlib

/-!
# x^2 ≡ x (mod p) only for x ≡ 0 or 1

The question asks to show that for a prime `p`, the solutions of `x^2 ≡ x (mod p)` are exactly the integers with `x ≡ 0` or `x ≡ 1 (mod p)`.
Formalized here: for a prime `p` and an integer `x` with `x ^ 2 ≡ x [ZMOD p]`, `x ≡ 0 [ZMOD p]` or `x ≡ 1 [ZMOD p]`.

Source: https://math.stackexchange.com/questions/2469075
-/

namespace OMA.S_mse_2469075

theorem main : ∀ p : ℕ, p.Prime → ∀ x : ℤ, x ^ 2 ≡ x [ZMOD p] → x ≡ 0 [ZMOD p] ∨ x ≡ 1 [ZMOD p] := by
  sorry

end OMA.S_mse_2469075
