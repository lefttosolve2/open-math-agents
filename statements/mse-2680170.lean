import Mathlib

/-!
# If x_{2n}, x_{2n+1}, x_{3n} converge, then x_n converges

The question: in a metric space, let `(xₙ)` be a sequence such that `(x_{2n})`, `(x_{2n+1})` and `(x_{3n})` all converge (not assumed to the same limit); show that `(xₙ)` converges. `(x_{6n})` is a subsequence of both `(x_{2n})` and `(x_{3n})`, and `(x_{6n+3})` of both `(x_{2n+1})` and `(x_{3n})`, so all three limits agree; then the even and odd terms both tend to that limit.

Source: https://math.stackexchange.com/questions/2680170
-/

namespace OMA.S_mse_2680170

theorem main : ∀ (X : Type) [MetricSpace X] (x : ℕ → X) (a b c : X), Filter.Tendsto (fun n => x (2 * n)) Filter.atTop (nhds a) → Filter.Tendsto (fun n => x (2 * n + 1)) Filter.atTop (nhds b) → Filter.Tendsto (fun n => x (3 * n)) Filter.atTop (nhds c) → ∃ L, Filter.Tendsto x Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_2680170
