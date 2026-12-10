import Mathlib

namespace OMA.S_mo_76546

/-- Hahn–Banach Theorem: every continuous linear functional `f` on a subspace `p` of a
seminormed space `E` over `ℝ` or `ℂ` extends to a continuous linear functional `g` on `E`
with the same operator norm. -/
theorem main :
    ∀ {𝕜 E : Type} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
      (p : Subspace 𝕜 E) (f : p →L[𝕜] 𝕜),
      ∃ g : E →L[𝕜] 𝕜, (∀ x : p, g x = f x) ∧ ‖g‖ = ‖f‖ := by
  sorry

end OMA.S_mo_76546
