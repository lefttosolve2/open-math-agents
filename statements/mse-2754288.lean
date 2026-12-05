import Mathlib

/-!
# a^20 ≡ 1 mod 440 when gcd(a, 440) = 1

The question asks to prove that `a^20 ≡ 1 (mod 440)` if `gcd(a, 440) = 1`. Formalized for integers `a`; `440 = 8 · 5 · 11`.

Source: https://math.stackexchange.com/questions/2754288
-/

namespace OMA.S_mse_2754288

theorem main : ∀ a : ℤ, Int.gcd a 440 = 1 → a ^ 20 ≡ 1 [ZMOD 440] := by
  sorry

end OMA.S_mse_2754288
