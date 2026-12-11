import Mathlib

/-!
# If (aₙ) is bounded and |q| < 1, then xₙ = ∑_{k=1}^n a_k q^k converges

The question: for a bounded real sequence `(aₙ)` and `0 < |q| < 1`, prove `xₙ = ∑_{k=1}^n a_k q^k` converges. The condition `q ≠ 0` is not needed and is dropped. The sum is indexed `k + 1` for `k ∈ range n`. With `|aₙ| ≤ M`, the terms are bounded by `M|q|^k`, a convergent geometric series, so the series converges absolutely.

Source: https://math.stackexchange.com/questions/2434590
-/

namespace OMA.S_mse_2434590

theorem main : ∀ (a : ℕ → ℝ) (q : ℝ), (∃ M, ∀ n, |a n| ≤ M) → |q| < 1 → ∃ L, Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, a (k + 1) * q ^ (k + 1)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2434590
