import Mathlib

/-!
# a^7 ≡ a (mod 42)

The question asks to prove `a^7 ≡ a (mod 42)`.
Formalized here for every integer `a`.

Source: https://math.stackexchange.com/questions/245378
-/

namespace OMA.S_mse_245378

theorem main : ∀ a : ℤ, a ^ 7 ≡ a [ZMOD 42] := by
  sorry

end OMA.S_mse_245378
