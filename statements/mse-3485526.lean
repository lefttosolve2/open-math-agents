import Mathlib

/-!
# The sequence s_{n+1} = sqrt(2 + sqrt(s_n)) from sqrt 2 stays below 2

The question asks for an induction proof that `s_n < 2` for the sequence `s_1 = sqrt 2`,
`s_{n+1} = sqrt(2 + sqrt(s_n))`.
Formalized here: for a real sequence `s` with `s 0 = sqrt 2` and `s (n+1) = sqrt (2 + sqrt (s n))`, `s n < 2`.

Source: https://math.stackexchange.com/questions/3485526
-/

namespace OMA.S_mse_3485526

theorem main : ∀ s : ℕ → ℝ, s 0 = Real.sqrt 2 → (∀ n, s (n + 1) = Real.sqrt (2 + Real.sqrt (s n))) → ∀ n, s n < 2 := by
  sorry

end OMA.S_mse_3485526
