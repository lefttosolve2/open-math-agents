import OMAStatements.S_mo_279679

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hxr hxcs
  refine le_min ?_ ?_
  · exact le_trans (real_inner_le_norm x g) (mul_le_mul_of_nonneg_right hxr (norm_nonneg g))
  · have hsplit : inner ℝ x g = inner ℝ c g + inner ℝ (x - c) g := by
      rw [inner_sub_left]; ring
    rw [hsplit]
    have h2 : inner ℝ (x - c) g ≤ s * ‖g‖ :=
      le_trans (real_inner_le_norm (x - c) g) (mul_le_mul_of_nonneg_right hxcs (norm_nonneg g))
    linarith
