import Mathlib

/-!
# a^561 ≡ a (mod 561) for every positive integer a

The question asks to prove that for any positive integer `a`, `a^561 ≡ a (mod 561)`.

Source: https://math.stackexchange.com/questions/3780372
-/

namespace OMA.S_mse_3780372

theorem main : ∀ a : ℤ, 0 < a → a ^ 561 ≡ a [ZMOD 561] := by
  sorry

end OMA.S_mse_3780372
