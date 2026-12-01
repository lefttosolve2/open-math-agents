import Mathlib

namespace OMA.S_mo_244449

open Filter Set
open scoped Topology

/-- If the increase of a bounded Lyapunov function along the orbit dominates its
speed, the orbit converges to a single equilibrium, even when equilibria are non-isolated. -/
theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : E → E) (x : ℝ → E) (V : E → ℝ) (dV : ℝ → ℝ),
      Continuous f →
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) →
      (∀ t ≥ 0, HasDerivAt (V ∘ x) (dV t) t) →
      (∀ t ≥ 0, ‖f (x t)‖ ≤ dV t) →
      BddAbove ((V ∘ x) '' Ici 0) →
      ∃ a, Tendsto x atTop (𝓝 a) ∧ f a = 0 := by
  sorry

end OMA.S_mo_244449
