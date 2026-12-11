import Mathlib

/-!
# x ↦ inf_{a ∈ S} |x - a| is uniformly continuous

The question asks to prove that `f(x) = inf{|x - a| : a ∈ S}` is uniformly continuous for `S ⊆ ℝ`.
Formalized here with `Metric.infDist`.

Source: https://math.stackexchange.com/questions/4427231
-/

namespace OMA.S_mse_4427231

theorem main : ∀ S : Set ℝ, UniformContinuous (fun x : ℝ => Metric.infDist x S) := by
  sorry

end OMA.S_mse_4427231
