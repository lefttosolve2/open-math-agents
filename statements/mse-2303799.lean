import Mathlib

/-!
# cos(2π/(2n+1)) + cos(4π/(2n+1)) + ⋯ + cos(2nπ/(2n+1)) = −1/2

The question: prove that `cos(2π/(2n+1)) + cos(4π/(2n+1)) + cos(6π/(2n+1)) + ⋯ + cos(2nπ/(2n+1)) = −1/2`. Stated for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2303799
-/

namespace OMA.S_mse_2303799

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc (1 : ℕ) n, Real.cos (2 * k * Real.pi / (2 * n + 1)) = -1 / 2 := by
  sorry

end OMA.S_mse_2303799
