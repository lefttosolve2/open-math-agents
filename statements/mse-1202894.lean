import Mathlib

/-!
# a^145 ≡ a (mod 133) for all integers a

The question asks to prove that for all `a ∈ ℤ`, `a^{145} ≡ a (mod 133)`.

Source: https://math.stackexchange.com/questions/1202894
-/

namespace OMA.S_mse_1202894

theorem main : ∀ a : ℤ, a ^ 145 ≡ a [ZMOD 133] := by
  sorry

end OMA.S_mse_1202894
