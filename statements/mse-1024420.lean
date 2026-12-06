import Mathlib

/-!
# For even k ≥ 2, xᵏ + xᵏ⁻¹ + ⋯ + 1 has no linear factor over ℝ

The question: show that no linear polynomial divides `xᵏ + xᵏ⁻¹ + ⋯ + 1` when `k ≥ 2` is even. Stated over `ℝ` as the equivalent statement that the polynomial has no real root. If the sum vanishes at `x`, then `xᵏ⁺¹ − 1 = (x − 1)·(sum) = 0`; as `k + 1` is odd, `x = 1`, but there the sum is `k + 1 ≠ 0`.

Source: https://math.stackexchange.com/questions/1024420
-/

namespace OMA.S_mse_1024420

theorem main : ∀ k : ℕ, 2 ≤ k → Even k → ∀ x : ℝ, ∑ i ∈ Finset.range (k + 1), x ^ i ≠ 0 := by
  sorry

end OMA.S_mse_1024420
