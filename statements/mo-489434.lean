import Mathlib

namespace OMA.S_mo_489434

/-- Cauchy–Schwarz Inequality: in any inner product space over `ℝ` or `ℂ`,
`‖⟪x, y⟫‖ ≤ ‖x‖ * ‖y‖`. -/
theorem main :
    ∀ {𝕜 E : Type} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x y : E),
      ‖@inner 𝕜 E _ x y‖ ≤ ‖x‖ * ‖y‖ := by
  sorry

end OMA.S_mo_489434
