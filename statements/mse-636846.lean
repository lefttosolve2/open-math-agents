import Mathlib

/-!
# n^7 ≡ n^3 (mod 40)

The question asks for a proof that `n^7 ≡ n^3 (mod 40)` for all integers `n`.
Formalized here: that congruence for every integer `n`.

Source: https://math.stackexchange.com/questions/636846
-/

namespace OMA.S_mse_636846

theorem main : ∀ n : ℤ, n ^ 7 ≡ n ^ 3 [ZMOD 40] := by
  sorry

end OMA.S_mse_636846
