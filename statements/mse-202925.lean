import Mathlib

/-!
# Σ xᵏ converges uniformly on [a, b] for −1 < a < b < 1

The question: show that the geometric series `Σ_{k≥0} xᵏ` converges uniformly on any interval `[a, b]` with `−1 < a < b < 1`. Stated: the partial sums converge uniformly on `[a, b]` to `1/(1 − x)`. With `r = max(|a|, |b|) < 1`, for `x ∈ [a, b]` the error is `|x|ⁿ/(1 − x) ≤ rⁿ/(1 − b)`, which tends to `0`.

Source: https://math.stackexchange.com/questions/202925
-/

namespace OMA.S_mse_202925

theorem main : ∀ a b : ℝ, -1 < a → a < b → b < 1 → TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => ∑ k ∈ Finset.range n, x ^ k) (fun x => 1 / (1 - x)) Filter.atTop (Set.Icc a b) := by
  sorry

end OMA.S_mse_202925
