import OMAStatements.S_mo_279679
import Mathlib

-- Credit: @Oceanswave

/-!
Pointwise support-function bound for the intersection of two balls in a real inner product space:
Cauchy-Schwarz applied to `x` and `x - c` gives `⟪x, g⟫_ℝ ≤ r * ‖g‖` and
`⟪x, g⟫_ℝ = ⟪c, g⟫_ℝ + ⟪x - c, g⟫_ℝ ≤ ⟪c, g⟫_ℝ + s * ‖g‖`.
-/

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hxr hxcs
  refine le_min ?_ ?_
  · exact (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right hxr (norm_nonneg g))
  · have h1 : ⟪x - c, g⟫_ℝ ≤ s * ‖g‖ :=
      (real_inner_le_norm (x - c) g).trans (mul_le_mul_of_nonneg_right hxcs (norm_nonneg g))
    rw [inner_sub_left] at h1
    linarith
