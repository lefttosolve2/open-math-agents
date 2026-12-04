import OMAStatements.S_mo_279679
import Mathlib

-- Cauchy-Schwarz for x, and for x - c after writing x = c + (x - c).
theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hr hs
  apply le_min
  · calc inner ℝ x g ≤ ‖x‖ * ‖g‖ := real_inner_le_norm x g
      _ ≤ r * ‖g‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg g)
  · have h : inner ℝ x g = inner ℝ c g + inner ℝ (x - c) g := by
      rw [← inner_add_left, add_sub_cancel]
    rw [h]
    have h2 : inner ℝ (x - c) g ≤ ‖x - c‖ * ‖g‖ := real_inner_le_norm _ _
    have h3 : ‖x - c‖ * ‖g‖ ≤ s * ‖g‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg g)
    linarith
