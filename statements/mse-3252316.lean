import Mathlib

/-!
# Σ_{r=1}^n cos((2r−1)θ) = sin(2nθ)/(2 sin θ)

The question: prove by induction that `Σ_{r=1}^n cos((2r − 1)θ) = sin(2nθ)/(2 sin θ)` for all positive integers `n`. The hypothesis `sin θ ≠ 0` is added: the right side is undefined otherwise.

Source: https://math.stackexchange.com/questions/3252316
-/

namespace OMA.S_mse_3252316

theorem main : ∀ θ : ℝ, Real.sin θ ≠ 0 → ∀ n : ℕ, 1 ≤ n → ∑ r ∈ Finset.Icc (1 : ℕ) n, Real.cos ((2 * (r : ℝ) - 1) * θ) = Real.sin (2 * n * θ) / (2 * Real.sin θ) := by
  sorry

end OMA.S_mse_3252316
