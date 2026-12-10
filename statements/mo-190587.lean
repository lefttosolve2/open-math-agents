import Mathlib

namespace OMA.S_mo_190587

/-- Banach Open Mapping Theorem: every surjective continuous linear map between real Banach
spaces is an open map. -/
theorem main :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : E →L[ℝ] F), Function.Surjective f → IsOpenMap f := by
  sorry

end OMA.S_mo_190587
