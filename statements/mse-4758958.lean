import Mathlib

/-!
# For even n, xⁿ + xⁿ⁻¹ + ⋯ + x + 1 has no real roots

The question: show that if `n` is even, then `p(x) = xⁿ + xⁿ⁻¹ + ⋯ + x + 1` has no real roots. `(x − 1)p(x) = xⁿ⁺¹ − 1`, so a root has `xⁿ⁺¹ = 1` with `n + 1` odd, hence `x = 1`; but `p(1) = n + 1 ≠ 0`.

Source: https://math.stackexchange.com/questions/4758958
-/

namespace OMA.S_mse_4758958

theorem main : ∀ n : ℕ, Even n → ∀ x : ℝ, ∑ i ∈ Finset.range (n + 1), x ^ i ≠ 0 := by
  sorry

end OMA.S_mse_4758958
