import Mathlib

/-!
# (n+1)/(n+2) → 1, by ε-N

The question: prove from first principles (an `ε-N` proof) that `aₙ = (n+1)/(n+2)` converges. The limit is `1`: `|aₙ − 1| = 1/(n+2)`, which is below `ε` once `n > 1/ε`. Stated in `ε-N` form.

Source: https://math.stackexchange.com/questions/676816
-/

namespace OMA.S_mse_676816

theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |((n : ℝ) + 1) / ((n : ℝ) + 2) - 1| < ε := by
  sorry

end OMA.S_mse_676816
