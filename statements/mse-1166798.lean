import Mathlib

/-!
# 7!^(1/7) < 8!^(1/8)

The question asks to prove `(7!)^{1/7} < (8!)^{1/8}`.
Formalized here with real powers.

Source: https://math.stackexchange.com/questions/1166798
-/

namespace OMA.S_mse_1166798

theorem main : ((Nat.factorial 7 : ℕ) : ℝ) ^ ((1 : ℝ) / 7) < ((Nat.factorial 8 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := by
  sorry

end OMA.S_mse_1166798
