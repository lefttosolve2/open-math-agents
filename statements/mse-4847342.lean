import Mathlib

/-!
# a_{n+1} = sqrt(16 + |a_n|) with a_0 = 4 stays at most 5

The question asks to prove `a_n ≤ 5` for `a_{n+1} = √(16 + |a_n|)`, `a_0 = 4`.
Formalized here for a real sequence: `a_n ≤ 5` for every `n`.

Source: https://math.stackexchange.com/questions/4847342
-/

namespace OMA.S_mse_4847342

theorem main : ∀ a : ℕ → ℝ, a 0 = 4 → (∀ n : ℕ, a (n + 1) = Real.sqrt (16 + |a n|)) → ∀ n : ℕ, a n ≤ 5 := by
  sorry

end OMA.S_mse_4847342
