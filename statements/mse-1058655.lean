import Mathlib

/-!
# Sum of 6r for r = 0..n is 3n(n+1)

The question asks to prove `∑_{r=0}^n 6r = 3n(n+1)`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/1058655
-/

namespace OMA.S_mse_1058655

theorem main : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), 6 * r = 3 * n * (n + 1) := by
  sorry

end OMA.S_mse_1058655
