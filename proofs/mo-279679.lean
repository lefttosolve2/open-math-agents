import OMAStatements.S_mo_279679
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hs
  have h1 : ⟪x, g⟫_ℝ ≤ r * ‖g‖ :=
    (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg g))
  have h2 : ⟪x - c, g⟫_ℝ ≤ s * ‖g‖ :=
    (real_inner_le_norm _ g).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg g))
  rw [inner_sub_left] at h2
  exact le_min h1 (by linarith)

