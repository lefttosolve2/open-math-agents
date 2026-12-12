import Mathlib

/-!
# 2ⁿ · n! ≤ (n + 1)ⁿ

The question asks to prove `2ⁿ · n! ≤ (n + 1)ⁿ` by induction.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/647982
-/

namespace OMA.S_mse_647982

theorem main : ∀ n : ℕ, 2 ^ n * n.factorial ≤ (n + 1) ^ n := by
  sorry

end OMA.S_mse_647982
