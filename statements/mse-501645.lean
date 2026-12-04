import Mathlib

/-!
# d^13 ≡ d (mod 10)

The question asks to prove `d^{13} ≡ d (mod 10)`.
Formalized here for every integer `d`.

Source: https://math.stackexchange.com/questions/501645
-/

namespace OMA.S_mse_501645

theorem main : ∀ d : ℤ, d ^ 13 ≡ d [ZMOD 10] := by
  sorry

end OMA.S_mse_501645
