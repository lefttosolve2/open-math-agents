import Mathlib

/-!
# a + 2b ≡ 0 mod 3 iff a ≡ b mod 3

For integers `a` and `b`: `a + 2b ≡ 0 (mod 3)` if and only if `a ≡ b (mod 3)`.

Source: https://math.stackexchange.com/questions/3031910
-/

namespace OMA.S_mse_3031910

theorem main : ∀ a b : ℤ, a + 2 * b ≡ 0 [ZMOD 3] ↔ a ≡ b [ZMOD 3] := by
  sorry

end OMA.S_mse_3031910
