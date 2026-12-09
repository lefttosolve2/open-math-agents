import Mathlib

/-!
# 1/(1·5) + 1/(5·9) + ... + 1/((4n−3)(4n+1)) = n/(4n+1)

The question: for `n ≥ 1` let `aₙ = 1/(1·5) + 1/(5·9) + ⋯ + 1/((4n−3)(4n+1))`; guess a formula and prove it by induction. The formula is `aₙ = n/(4n+1)`. Formalized over `ℚ` with the sum indexed `k = 1, …, n` as `k + 1` for `k ∈ range n`; the `n = 0` case (empty sum, `0 = 0`) is included.

Source: https://math.stackexchange.com/questions/2284350
-/

namespace OMA.S_mse_2284350

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℚ) / ((4 * ((k : ℚ) + 1) - 3) * (4 * ((k : ℚ) + 1) + 1)) = (n : ℚ) / (4 * (n : ℚ) + 1) := by
  sorry

end OMA.S_mse_2284350
