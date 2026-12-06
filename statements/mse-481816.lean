import Mathlib

/-!
# 1³ + 2³ + ⋯ + n³ < n⁴ for n ≥ 2

The question: prove that `1³ + 2³ + ⋯ + n³ < n⁴`. Formalized for `n ≥ 2` (at `n = 1` both sides are `1`). By induction: the step uses `(n+1)⁴ = n⁴ + (n+1)³ + (3n³ + 3n² + n)`.

Source: https://math.stackexchange.com/questions/481816
-/

namespace OMA.S_mse_481816

theorem main : ∀ n : ℕ, 2 ≤ n → ∑ i ∈ Finset.Icc 1 n, i ^ 3 < n ^ 4 := by
  sorry

end OMA.S_mse_481816
