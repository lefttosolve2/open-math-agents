import OMAStatements.S_mo_160324

theorem OMA.solution : type_of% @OMA.S_mo_160324.main := by
  intro A _ f g M hf hg
  have h : f * f - g * g = f * (f - g) + (f - g) * g := by noncomm_ring
  rw [h]
  calc
    _ ≤ ‖f * (f - g)‖ + ‖(f - g) * g‖ := norm_add_le _ _
    _ ≤ ‖f‖ * ‖f - g‖ + ‖f - g‖ * ‖g‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = (‖f‖ + ‖g‖) * ‖f - g‖ := by ring
    _ ≤ 2 * M * ‖f - g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
