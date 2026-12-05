import Mathlib

/-!
# Is every infinite decimal expansion convergent?

The question asks whether every infinite decimal (such as `0.12112211122211112222...`) is convergent.
Formalized here: for any digit sequence `d : ℕ → ℕ` with every `d n < 10`, the series `∑ d n / 10 ^ n` is summable.

Source: https://math.stackexchange.com/questions/3855773
-/

namespace OMA.S_mse_3855773

theorem main : ∀ d : ℕ → ℕ, (∀ n, d n < 10) → Summable (fun n : ℕ => (d n : ℝ) / 10 ^ n) := by
  sorry

end OMA.S_mse_3855773
