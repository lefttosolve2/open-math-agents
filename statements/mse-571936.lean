import Mathlib

/-!
# n^4 leaves remainder 0 or 1 when divided by 8

The question asks for a proof that for every integer `n`, the remainder of `n^4` divided by `8` is `0` or `1`.
Formalized here: for every integer `n`, `n ^ 4 % 8 = 0 ∨ n ^ 4 % 8 = 1`.

Source: https://math.stackexchange.com/questions/571936
-/

namespace OMA.S_mse_571936

theorem main : ∀ n : ℤ, n ^ 4 % 8 = 0 ∨ n ^ 4 % 8 = 1 := by
  sorry

end OMA.S_mse_571936
