import Mathlib

/-!
# sum_(k=1)^n C(2n-1, n-k) = 4^(n-1)

The question asks to prove `∑_{k=1}^{n} C(2n-1, n-k) = 4^{n-1}`.
Formalized here for natural `n ≥ 1` (at `n = 0` the left side is an empty sum and `4^{-1}` is not a natural number).

Source: https://math.stackexchange.com/questions/2748098
-/

namespace OMA.S_mse_2748098

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (2 * n - 1).choose (n - k) = 4 ^ (n - 1) := by
  sorry

end OMA.S_mse_2748098
