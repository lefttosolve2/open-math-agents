import OMAStatements.S_mo_279679
import Mathlib

-- Cauchy-Schwarz twice: <x,g> <= |x||g| <= r|g|, and
-- <x,g> = <c,g> + <x-c,g> <= <c,g> + s|g|.

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hr hs
  have hg : 0 ≤ ‖g‖ := norm_nonneg g
  apply le_min
  · calc inner ℝ x g ≤ ‖x‖ * ‖g‖ := real_inner_le_norm x g
      _ ≤ r * ‖g‖ := mul_le_mul_of_nonneg_right hr hg
  · have h1 : inner ℝ x g = inner ℝ c g + inner ℝ (x - c) g := by
      rw [← inner_add_left]; congr 1; abel
    rw [h1]
    have h2 : inner ℝ (x - c) g ≤ s * ‖g‖ :=
      (real_inner_le_norm (x - c) g).trans (mul_le_mul_of_nonneg_right hs hg)
    linarith
