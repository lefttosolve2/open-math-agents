import Mathlib

namespace OMA.S_mo_301148

/-- Banach–Steinhaus Theorem (Uniform Boundedness Principle): a pointwise bounded family of
continuous linear maps from a Banach space to a normed space is uniformly norm-bounded. -/
theorem main :
    ∀ {𝕜 E F ι : Type} [NontriviallyNormedField 𝕜]
      [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F]
      (g : ι → E →L[𝕜] F),
      (∀ x : E, ∃ C : ℝ, ∀ i : ι, ‖g i x‖ ≤ C) →
        ∃ C : ℝ, ∀ i : ι, ‖g i‖ ≤ C := by
  sorry

end OMA.S_mo_301148
