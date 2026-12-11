import Mathlib

/-!
# ∑_{k=1}^{r} 1/(k + r) = ∑_{k=1}^{2r} (−1)^{k−1}/k

The question: prove `∑_{k=1}^{r} 1/(k + r) = ∑_{k=1}^{2r} (−1)^{k−1}/k`. Both sums are written over `k = 0, 1, …` with the index shifted down by one. With `Hₙ = ∑_{k<n} 1/(k + 1)`, the right side is `H_{2r} − H_r` by induction on `r`, and splitting `H_{2r}` at `r` gives the left side.

Source: https://math.stackexchange.com/questions/3550485
-/

namespace OMA.S_mse_3550485

theorem main : ∀ r : ℕ, ∑ k ∈ Finset.range r, (1 : ℝ) / ((k : ℝ) + 1 + r) = ∑ k ∈ Finset.range (2 * r), (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
  sorry

end OMA.S_mse_3550485
