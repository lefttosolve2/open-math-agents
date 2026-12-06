import Mathlib

/-!
# If ∑|aₙ| < ∞, then ∑ aₙxⁿ converges uniformly on [0,1]

The question: if `∑ |aₙ| < ∞`, prove that `∑ aₙxⁿ` converges uniformly for `x ∈ [0,1]`. Formalized as uniform convergence on `[0,1]` of the partial sums to the sum. On `[0,1]`, `|aₙxⁿ| ≤ |aₙ|`, so the Weierstrass M-test applies.

Source: https://math.stackexchange.com/questions/2186807
-/

namespace OMA.S_mse_2186807

theorem main : ∀ a : ℕ → ℝ, Summable (fun n => |a n|) → TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, a n * x ^ n) (fun x => ∑' n, a n * x ^ n) Filter.atTop (Set.Icc 0 1) := by
  sorry

end OMA.S_mse_2186807
