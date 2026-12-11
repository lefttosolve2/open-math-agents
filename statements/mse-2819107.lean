import Mathlib

/-!
# Consecutive even integers with product 168

The question asks to find two consecutive even integers whose product is `168`.
Formalized here: an even integer `n` with `n (n+2) = 168` is `12` or `-14`.

Source: https://math.stackexchange.com/questions/2819107
-/

namespace OMA.S_mse_2819107

theorem main : ∀ n : ℤ, Even n → n * (n + 2) = 168 → n = 12 ∨ n = -14 := by
  sorry

end OMA.S_mse_2819107
