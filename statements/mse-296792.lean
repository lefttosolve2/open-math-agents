import Mathlib

/-!
# If Σ aₙ²n² converges, then Σ |aₙ| converges

The question: for a real sequence with `Σ aₙ² n²` convergent, prove that `Σ |aₙ|` converges. For `n ≥ 1`, `0 ≤ (|aₙ| n − 1/n)²` gives `|aₙ| ≤ (aₙ² n² + 1/n²)/2`, and both series on the right converge. The `n = 0` term of `Σ aₙ² n²` is `0`, so `a₀` is free, which does not affect convergence.

Source: https://math.stackexchange.com/questions/296792
-/

namespace OMA.S_mse_296792

theorem main : ∀ a : ℕ → ℝ, Summable (fun n : ℕ => a n ^ 2 * (n : ℝ) ^ 2) → Summable (fun n : ℕ => |a n|) := by
  sorry

end OMA.S_mse_296792
