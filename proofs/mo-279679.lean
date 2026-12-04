import OMAStatements.S_mo_279679
import Mathlib

open scoped InnerProductSpace
open OMA.S_mo_279679

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hxc
  apply le_min
  · calc ⟪x, g⟫_ℝ ≤ ‖x‖*‖g‖ := real_inner_le_norm x g
      _ ≤ r*‖g‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg g)
  · have h1 : ⟪x, g⟫_ℝ = ⟪c, g⟫_ℝ + ⟪x - c, g⟫_ℝ := by rw [inner_sub_left]; ring
    have h2 := real_inner_le_norm (x - c) g
    have h3 := mul_le_mul_of_nonneg_right hxc (norm_nonneg g)
    linarith
