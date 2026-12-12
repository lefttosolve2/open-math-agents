import Mathlib

/-!
# a_0 = 5, a_{n+1} a_n = a_n² + 1: ⌊a_1000⌋ = 45

The question asks for `⌊a_1000⌋` where `a_0 = 5` and `a_{n+1} a_n = a_n² + 1` for all `n ≥ 0`.
Formalized here for a real sequence with that recurrence: `⌊a_1000⌋ = 45`.

Source: https://math.stackexchange.com/questions/2803047
-/

namespace OMA.S_mse_2803047

theorem main : ∀ a : ℕ → ℝ, a 0 = 5 → (∀ n, a (n + 1) * a n = a n ^ 2 + 1) → ⌊a 1000⌋ = 45 := by
  sorry

end OMA.S_mse_2803047
