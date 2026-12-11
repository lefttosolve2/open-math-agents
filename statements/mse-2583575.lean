import Mathlib

/-!
# Σ_{k=1}^{n} 1/(n+k) < ln 2

The question asks to prove `Σ_{k=1}^{n} 1/(n+k) < ln 2`.
Formalized here for every natural `n ≥ 1`, with the sum written over `k ∈ range n` of `1/(n+k+1)`.

Source: https://math.stackexchange.com/questions/2583575
-/

namespace OMA.S_mse_2583575

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + (k : ℝ) + 1) < Real.log 2 := by
  sorry

end OMA.S_mse_2583575
