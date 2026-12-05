import Mathlib

/-!
# n^2 - n is even for n >= 0

The question asks to prove by induction that for all `n ≥ 0`, `n^2 - n` is even.
Formalized here for natural `n` (where `n ≤ n^2`, so the subtraction is exact).

Source: https://math.stackexchange.com/questions/2521845
-/

namespace OMA.S_mse_2521845

theorem main : ∀ n : ℕ, Even (n ^ 2 - n) := by
  sorry

end OMA.S_mse_2521845
