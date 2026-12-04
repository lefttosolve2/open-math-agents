import OMAStatements.S_mo_279679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hxc
  refine le_min ?_ ?_
  · exact (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg g))
  · have h1 : inner ℝ x g = inner ℝ c g + inner ℝ (x - c) g := by
      rw [inner_sub_left]
      ring
    have h2 : inner ℝ (x - c) g ≤ s * ‖g‖ :=
      (real_inner_le_norm (x - c) g).trans (mul_le_mul_of_nonneg_right hxc (norm_nonneg g))
    linarith
