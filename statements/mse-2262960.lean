import Mathlib

/-!
# (1/k)(1 + 2 + ⋯ + k) is an integer multiple of 1/2

The question: show `(1/k) ∑_{i=1}^k i = x/2` for an integer `x`. Formalized for `k ≥ 1` over `ℚ`. Since `∑_{i=1}^k i = k(k + 1)/2`, the quotient is `(k + 1)/2`, so `x = k + 1`.

Source: https://math.stackexchange.com/questions/2262960
-/

namespace OMA.S_mse_2262960

theorem main : ∀ k : ℕ, 1 ≤ k → ∃ x : ℤ, (∑ i ∈ Finset.Icc 1 k, (i : ℚ)) / k = x / 2 := by
  sorry

end OMA.S_mse_2262960
