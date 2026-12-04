import Mathlib

/-!
# 6 divides 2n^3 + 3n^2 + n

The question asks to prove that `6 ∣ 2n^3 + 3n^2 + n`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/47734
-/

namespace OMA.S_mse_47734

theorem main : ∀ n : ℕ, 6 ∣ 2 * n ^ 3 + 3 * n ^ 2 + n := by
  sorry

end OMA.S_mse_47734
