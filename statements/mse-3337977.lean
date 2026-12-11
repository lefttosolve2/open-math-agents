import Mathlib

/-!
# (x + y)^5 ≡ 2 (mod 5) implies x + y ≡ 2 (mod 5)

The question asks to prove that if `(x+y)^5 ≡ 2 (mod 5)` then `x + y ≡ 2 (mod 5)`.
Formalized here for integers `x, y` with `Int.ModEq`.

Source: https://math.stackexchange.com/questions/3337977
-/

namespace OMA.S_mse_3337977

theorem main : ∀ x y : ℤ, (x + y) ^ 5 ≡ 2 [ZMOD 5] → x + y ≡ 2 [ZMOD 5] := by
  sorry

end OMA.S_mse_3337977
