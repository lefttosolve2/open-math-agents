import Mathlib

/-!
# 100! is not divisible by 101

The question asks whether the argument that `100!` is not divisible by the prime `101` is a proof.
Formalized here: `¬ 101 ∣ 100!`.

Source: https://math.stackexchange.com/questions/2840872
-/

namespace OMA.S_mse_2840872

theorem main : ¬ (101 ∣ Nat.factorial 100) := by
  sorry

end OMA.S_mse_2840872
