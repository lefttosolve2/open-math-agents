import Mathlib

/-!
# If gcd(a, 42) = 1 then a^6 ≡ 1 (mod 168)

The question asks to show that if `gcd(a, 42) = 1`, then `a^6 ≡ 1 (mod 168)`.
Formalized here for all integers `a`.

Source: https://math.stackexchange.com/questions/962573
-/

namespace OMA.S_mse_962573

theorem main : ∀ a : ℤ, Int.gcd a 42 = 1 → a ^ 6 ≡ 1 [ZMOD 168] := by
  sorry

end OMA.S_mse_962573
