import Mathlib

/-!
# 3i^2 + 3i + 7 = j^3 has no solutions in natural numbers

The question asks to prove that there are no natural numbers `i`, `j` with `3i² + 3i + 7 = j³`.

Source: https://math.stackexchange.com/questions/232035
-/

namespace OMA.S_mse_232035

theorem main : ¬ ∃ i j : ℕ, 3 * i ^ 2 + 3 * i + 7 = j ^ 3 := by
  sorry

end OMA.S_mse_232035
