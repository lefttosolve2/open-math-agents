import Mathlib

/-!
# (1 + 1/2 + ⋯ + 1/n)/ln n → 1

The question: prove `lim_{n→∞} (∑_{k=1}^n 1/k)/ln(n) = 1`. Stated for natural `n`, with the sum written `∑_{k<n} 1/(k+1)`. `H_n − ln n` converges (to the Euler–Mascheroni constant) and `ln n → ∞`, so `H_n/ln n = 1 + (H_n − ln n)/ln n → 1`.

Source: https://math.stackexchange.com/questions/1568957
-/

namespace OMA.S_mse_1568957

theorem main : Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)) / Real.log n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1568957
