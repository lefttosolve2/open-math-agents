import Mathlib

/-!
# C_{n+1} = 1 + C_n/(C_n + 1) with C_1 = 3/2 is increasing

The question asks for an induction proof that the sequence `C_{n+1} = 1 + C_n/(C_n+1)`, `C_1 = 3/2`, is monotonically increasing.
Formalized here: for `C : ℕ → ℝ` with `C 1 = 3/2` and the recurrence for `n ≥ 1`, `C n < C (n+1)` for all `n ≥ 1`.

Source: https://math.stackexchange.com/questions/3365155
-/

namespace OMA.S_mse_3365155

theorem main : ∀ C : ℕ → ℝ, C 1 = 3 / 2 → (∀ n, 1 ≤ n → C (n + 1) = 1 + C n / (C n + 1)) → ∀ n, 1 ≤ n → C n < C (n + 1) := by
  sorry

end OMA.S_mse_3365155
