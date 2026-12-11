import Mathlib

/-!
# sin(ln x) has no limit as x → 0⁺

The question: prove that `f(x) = sin(ln x)` does not have a limit (at `0⁺`, as the question's sequences show). Along `uₙ = e^{−2πn} → 0⁺` the values are `0`; along `vₙ = e^{−2πn + π/2} → 0⁺` they are `1`.

Source: https://math.stackexchange.com/questions/2230063
-/

namespace OMA.S_mse_2230063

theorem main : ¬ ∃ L : ℝ, Filter.Tendsto (fun x : ℝ => Real.sin (Real.log x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  sorry

end OMA.S_mse_2230063
