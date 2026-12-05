import Mathlib

/-!
# Σ_{i=0}^{n−1} i/2^i = 2 − (n+1)/2^(n−1)

The question: prove by induction that `Σ_{i=0}^{n−1} i/2^i = 2 − (n + 1)/2^(n−1)`. Stated for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/73584
-/

namespace OMA.S_mse_73584

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.range n, (i : ℝ) / 2 ^ i = 2 - ((n : ℝ) + 1) / 2 ^ (n - 1) := by
  sorry

end OMA.S_mse_73584
