import Mathlib

/-!
# lim_{x→0} 1/x does not exist

The question: using the sequential definition of functional limits, show that `lim_{x→0} 1/x` does not exist. Stated with the punctured neighbourhood filter at `0`: no real `L` is a limit. Approaching from the right, `1/x → +∞`, which rules out any finite limit.

Source: https://math.stackexchange.com/questions/801600
-/

namespace OMA.S_mse_801600

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun x : ℝ => 1 / x) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  sorry

end OMA.S_mse_801600
