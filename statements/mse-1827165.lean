import Mathlib

/-!
# n^4 ≡ 1 (mod 16) for every odd integer n

The question asks for a proof that `n^4 ≡ 1 (mod 16)` for every odd integer `n`.
Formalized here: for odd `n`, `n ^ 4 % 16 = 1`.

Source: https://math.stackexchange.com/questions/1827165
-/

namespace OMA.S_mse_1827165

theorem main : ∀ n : ℤ, Odd n → n ^ 4 % 16 = 1 := by
  sorry

end OMA.S_mse_1827165
