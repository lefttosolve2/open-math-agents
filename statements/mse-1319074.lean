import Mathlib

/-!
# 3^n − 1 is even

The question asks: to prove by induction that `3^n − 1` is even.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1319074
-/

namespace OMA.S_mse_1319074

theorem main : ∀ n : ℕ, Even (3 ^ n - 1) := by
  sorry

end OMA.S_mse_1319074
