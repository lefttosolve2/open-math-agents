import Mathlib

/-!
# n, n + 10, n + 20, n + 30 cannot all be prime

The question asks to show there is no integer `n > 0` such that `n, n + 10, n + 20, n + 30` are all prime. One of `n, n + 10, n + 20` is a multiple of `3`.

Source: https://math.stackexchange.com/questions/2691390
-/

namespace OMA.S_mse_2691390

theorem main : ∀ n : ℕ, 0 < n → ¬ (n.Prime ∧ (n + 10).Prime ∧ (n + 20).Prime ∧ (n + 30).Prime) := by
  sorry

end OMA.S_mse_2691390
