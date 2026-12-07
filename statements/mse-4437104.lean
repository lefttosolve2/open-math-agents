import Mathlib

/-!
# If d(xₙ, yₙ) → 0, then (xₙ) converges iff (yₙ) converges

The question: `(xₙ)` and `(yₙ)` are sequences in a metric space `(X, d)` with `d(xₙ, yₙ) → 0`; show that `(xₙ)` is convergent iff `(yₙ)` is. If `xₙ → p`, then `d(yₙ, p) ≤ d(xₙ, yₙ) + d(xₙ, p) → 0`, and symmetrically.

Source: https://math.stackexchange.com/questions/4437104
-/

namespace OMA.S_mse_4437104

theorem main : ∀ (X : Type) [MetricSpace X] (x y : ℕ → X), Filter.Tendsto (fun n => dist (x n) (y n)) Filter.atTop (nhds 0) → ((∃ p, Filter.Tendsto x Filter.atTop (nhds p)) ↔ ∃ q, Filter.Tendsto y Filter.atTop (nhds q)) := by
  sorry

end OMA.S_mse_4437104
