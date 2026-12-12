import Mathlib

/-!
# x + 2x^2 + ... + nx^n in closed form

The question asks to prove `x + 2x² + 3x³ + ⋯ + nxⁿ = (nx^{n+2} - (n+1)x^{n+1} + x)/(x-1)²`.
Formalized here for real `x ≠ 1` and every natural `n`.

Source: https://math.stackexchange.com/questions/533039
-/

namespace OMA.S_mse_533039

theorem main : ∀ x : ℝ, x ≠ 1 → ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * x ^ k) = (n * x ^ (n + 2) - (n + 1) * x ^ (n + 1) + x) / (x - 1) ^ 2 := by
  sorry

end OMA.S_mse_533039
