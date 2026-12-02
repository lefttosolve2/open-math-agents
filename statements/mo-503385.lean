import Mathlib

/-! Source: https://mathoverflow.net/questions/503385 -/

open Filter Topology

namespace OMA.S_mo_503385

/-- Uniform convexity is sufficient for weak convergence together with
convergence of the norms to imply norm convergence. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] (u : ℕ → E) (x : E),
    (∀ f : E →L[ℝ] ℝ, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) →
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖x‖) →
    Tendsto u atTop (𝓝 x) := by sorry

end OMA.S_mo_503385
