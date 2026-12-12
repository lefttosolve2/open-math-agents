import Mathlib

/-!
# 12 divides m iff 6 and 4 both divide m

The question asks for a proof that `12 ∣ m` if and only if both `6 ∣ m` and `4 ∣ m`.
Formalized here: for integers `m`, that equivalence.

Source: https://math.stackexchange.com/questions/1291698
-/

namespace OMA.S_mse_1291698

theorem main : ∀ m : ℤ, (12 : ℤ) ∣ m ↔ (6 : ℤ) ∣ m ∧ (4 : ℤ) ∣ m := by
  sorry

end OMA.S_mse_1291698
