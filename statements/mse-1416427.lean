import Mathlib

/-!
# A lower bound n^3/3 for the sum of the first squares

The question asks for a proof that `∑_{i=1}^n i^2 ≥ n^3/3` for all `n ≥ 1`.
Formalized here: for every natural `n`, `n^3/3 ≤ ∑_{i=0}^n i^2` in the reals.

Source: https://math.stackexchange.com/questions/1416427
-/

namespace OMA.S_mse_1416427

theorem main : ∀ n : ℕ, (n : ℝ) ^ 3 / 3 ≤ ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2 := by
  sorry

end OMA.S_mse_1416427
