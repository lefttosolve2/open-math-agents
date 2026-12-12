import Mathlib

/-!
# Sum of cos(k pi) C(n,k) is zero

The question asks to prove `∑_{k=0}^{n} cos(kπ)·C(n,k) = 0`.
At `n = 0` the sum is `1`, so it is formalized here for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/993975
-/

namespace OMA.S_mse_993975

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range (n + 1), Real.cos (k * Real.pi) * (n.choose k : ℝ) = 0 := by
  sorry

end OMA.S_mse_993975
