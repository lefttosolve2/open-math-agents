import OMAStatements.S_mo_279679
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hxc
  have hg := norm_nonneg g
  apply le_min
  · calc ⟪x, g⟫_ℝ ≤ ‖x‖ * ‖g‖ := real_inner_le_norm x g
      _ ≤ r * ‖g‖ := mul_le_mul_of_nonneg_right hx hg
  · have h1 : ⟪x, g⟫_ℝ = ⟪c, g⟫_ℝ + ⟪x - c, g⟫_ℝ := by rw [inner_sub_left]; ring
    have h2 : ⟪x - c, g⟫_ℝ ≤ s * ‖g‖ :=
      (real_inner_le_norm (x - c) g).trans (mul_le_mul_of_nonneg_right hxc hg)
    linarith
