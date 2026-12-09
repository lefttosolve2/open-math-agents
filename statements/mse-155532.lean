import Mathlib

/-!
# If gcd(a, 35) = 1 then a¹² ≡ 1 (mod 35)

The question asks to show that if `gcd(a, 35) = 1` then `a¹² ≡ 1 (mod 35)`.
Formalized here for integers `a`.

Source: https://math.stackexchange.com/questions/155532
-/

namespace OMA.S_mse_155532

theorem main : ∀ a : ℤ, Int.gcd a 35 = 1 → a ^ 12 ≡ 1 [ZMOD 35] := by
  sorry

end OMA.S_mse_155532
