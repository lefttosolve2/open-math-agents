import Mathlib

/-!
# sum_{i=1}^{2k} (-1)^(i+1)/i = sum_{i=k+1}^{2k} 1/i

The question asks to show `∑_{i=1}^{2k} (-1)^{i+1}/i = ∑_{i=k+1}^{2k} 1/i`.
Formalized here over `ℝ` for every `k : ℕ` (both sides are `0` at `k = 0`).

Source: https://math.stackexchange.com/questions/2258584
-/

namespace OMA.S_mse_2258584

theorem main : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ (i + 1) / i = ∑ i ∈ Finset.Icc (k + 1) (2 * k), (1 : ℝ) / i := by
  sorry

end OMA.S_mse_2258584
