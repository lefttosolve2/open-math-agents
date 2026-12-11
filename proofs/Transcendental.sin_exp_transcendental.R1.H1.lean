import OMAReductions.R_Transcendental_sin_exp_transcendental_R1

theorem OMA.solution : OMA.R_Transcendental_sin_exp_transcendental_R1.H1 := by
  refine ⟨Real.exp_pos 1, ?_⟩
  have he := Real.exp_one_lt_d9
  have hpi := Real.pi_gt_three
  linarith
