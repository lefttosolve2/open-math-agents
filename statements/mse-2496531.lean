import Mathlib

/-!
# If (a₂ₙ), (a₂ₙ₊₁) and (a₃ₙ) converge, then (aₙ) converges

The question: let `(aₙ)` be a sequence in a metric space such that the subsequences `(a₂ₙ)`, `(a₂ₙ₊₁)`, `(a₃ₙ)` converge; prove that `(aₙ)` converges. The sequence `(a₆ₙ)` is a subsequence of both `(a₂ₙ)` and `(a₃ₙ)`, and `(a₆ₙ₊₃)` of both `(a₂ₙ₊₁)` and `(a₃ₙ)`, so all three limits agree; the even and odd terms then share one limit.

Source: https://math.stackexchange.com/questions/2496531
-/

namespace OMA.S_mse_2496531

theorem main : ∀ (X : Type) [MetricSpace X] (a : ℕ → X), (∃ L, Filter.Tendsto (fun n => a (2 * n)) Filter.atTop (nhds L)) → (∃ L, Filter.Tendsto (fun n => a (2 * n + 1)) Filter.atTop (nhds L)) → (∃ L, Filter.Tendsto (fun n => a (3 * n)) Filter.atTop (nhds L)) → ∃ L, Filter.Tendsto a Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2496531
