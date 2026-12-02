import Mathlib

/-!
# 11^n ≡ 6 (mod 5)

The question asks for a proof that `11^n ≡ 6 (mod 5)` for every natural number `n`.
Formalized here: for every natural number `n`, `11 ^ n ≡ 6 [MOD 5]`.

Source: https://math.stackexchange.com/questions/1017885
-/

namespace OMA.S_mse_1017885

theorem main : ∀ n : ℕ, 11 ^ n ≡ 6 [MOD 5] := by
  sorry

end OMA.S_mse_1017885
