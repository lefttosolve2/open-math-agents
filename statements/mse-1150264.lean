import Mathlib

/-!
# 2^1092 ≡ 1 (mod 1093²) and 3^1092 ≢ 1 (mod 1093²)

The question asks for a proof that `2^1092 ≡ 1 (mod 1093²)` and `3^1092 ≢ 1 (mod 1093²)`.
Formalized here: both statements, for natural numbers.

Source: https://math.stackexchange.com/questions/1150264
-/

namespace OMA.S_mse_1150264

theorem main : 2 ^ 1092 ≡ 1 [MOD 1093 ^ 2] ∧ ¬ 3 ^ 1092 ≡ 1 [MOD 1093 ^ 2] := by
  sorry

end OMA.S_mse_1150264
