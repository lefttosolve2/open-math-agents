import Mathlib

/-!
# Every residue is a cube modulo a prime p ≡ 2 (mod 3)

The question asks to prove that `x^3 ≡ a (mod p)` has a solution when `p` is a prime with `p ≡ 2 (mod 3)`. Formalized for every integer `a`; the solution is `x = a^(2m+1)` where `p = 3m + 2`.

Source: https://math.stackexchange.com/questions/27338
-/

namespace OMA.S_mse_27338

theorem main : ∀ p : ℕ, p.Prime → p % 3 = 2 → ∀ a : ℤ, ∃ x : ℤ, x ^ 3 ≡ a [ZMOD p] := by
  sorry

end OMA.S_mse_27338
