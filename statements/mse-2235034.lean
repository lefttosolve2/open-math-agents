import Mathlib

/-!
# n^3 ≥ 3n^2 for n ≥ 3

The question asks how to show `n^3 ≥ 3n^2` for natural `n ≥ 3` without induction.
Formalized here: `3 * n ^ 2 ≤ n ^ 3` for natural `n ≥ 3`.

Source: https://math.stackexchange.com/questions/2235034
-/

namespace OMA.S_mse_2235034

theorem main : ∀ n : ℕ, 3 ≤ n → 3 * n ^ 2 ≤ n ^ 3 := by
  sorry

end OMA.S_mse_2235034
