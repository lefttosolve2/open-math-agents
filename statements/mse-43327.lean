import Mathlib

/-!
# The last digit of 7^(7^(7^(7^7))) is 3

The question: evaluate the last digit of the tower `7^7^7^7^7` (four exponentiations, right-associated). It is `3`. Since `7⁴ ≡ 1 (mod 10)`, `7ᵉ mod 10` depends on `e mod 4`; the exponent `e = 7^f` with `f` odd satisfies `e ≡ 7 ≡ 3 (mod 4)` (as `7² ≡ 1 (mod 4)`), and `7³ = 343`.

Source: https://math.stackexchange.com/questions/43327
-/

namespace OMA.S_mse_43327

theorem main : 7 ^ (7 ^ (7 ^ (7 ^ 7))) % 10 = 3 := by
  sorry

end OMA.S_mse_43327
