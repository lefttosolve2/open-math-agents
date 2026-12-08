import Mathlib

/-!
# If Σ aₙ² converges, then Σ aₙ/n converges

The question: for reals `a₁, a₂, …`, prove that if `Σ aₙ²` converges then `Σ aₙ/n` converges. Convergence is read as summability, the index runs over `ℕ`, and the term at `n = 0` is `a₀/0 = 0`, so it changes nothing. For `n ≥ 1`, `|aₙ|/n ≤ (aₙ² + 1/n²)/2`, and `Σ 1/n²` converges.

Source: https://math.stackexchange.com/questions/112579
-/

namespace OMA.S_mse_112579

theorem main : ∀ a : ℕ → ℝ, Summable (fun n => a n ^ 2) → Summable (fun n => a n / n) := by
  sorry

end OMA.S_mse_112579
