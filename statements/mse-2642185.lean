import Mathlib

/-!
# 2ⁿ > 10n² for all sufficiently large n

The question asks to prove that `2ⁿ > 10n²` for sufficiently large `n`.
Formalized here as: there is `N` with `2ⁿ > 10n²` for every natural `n ≥ N`.

Source: https://math.stackexchange.com/questions/2642185
-/

namespace OMA.S_mse_2642185

theorem main : ∃ N : ℕ, ∀ n ≥ N, 2 ^ n > 10 * n ^ 2 := by
  sorry

end OMA.S_mse_2642185
