import Mathlib

/-!
# sin x + sin 3x + ⋯ + sin((2n−1)x) = (1 − cos 2nx)/(2 sin x)

The question: prove by induction that `sin(x) + sin(3x) + ⋯ + sin((2n−1)x) = (1 − cos(2nx))/(2 sin x)` for `n ≥ 1`. Added hypothesis: `sin x ≠ 0`, which the right-hand side needs to be defined. The sum is indexed by `k ∈ range n` with term `sin((2k+1)x)`. The induction step is `2 sin x sin((2n+1)x) = cos(2nx) − cos((2n+2)x)`.

Source: https://math.stackexchange.com/questions/2298751
-/

namespace OMA.S_mse_2298751

theorem main : ∀ x : ℝ, Real.sin x ≠ 0 → ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range n, Real.sin ((2 * (k : ℝ) + 1) * x) = (1 - Real.cos (2 * (n : ℝ) * x)) / (2 * Real.sin x) := by
  sorry

end OMA.S_mse_2298751
