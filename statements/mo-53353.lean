import Mathlib

open Filter MeasureTheory Set
open scoped Topology

/-!
# The sine integral with exponential test weights

https://mathoverflow.net/questions/53353

Bazin evaluates the pairing with the weights exp (-t x) as
π / 2 minus arctan t. The right-hand limit gives the value π / 2
and supplies weights for any prescribed error in the question.
-/

namespace OMA.S_mo_53353

noncomputable def damped (t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), (Real.sin x / x) * Real.exp (-t * x)

theorem main :
    (∀ t > 0, damped t = Real.pi / 2 - Real.arctan t) ∧
    Tendsto damped (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  sorry

end OMA.S_mo_53353
