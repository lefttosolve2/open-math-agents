import Mathlib

/-!
# a^13 ≡ a (mod 3·7·13)

The question asks to show that `a^13 ≡ a (mod 3·7·13)`. Formalized for every integer `a`.

Source: https://math.stackexchange.com/questions/1780723
-/

namespace OMA.S_mse_1780723

theorem main : ∀ a : ℤ, a ^ 13 ≡ a [ZMOD 3 * 7 * 13] := by
  sorry

end OMA.S_mse_1780723
