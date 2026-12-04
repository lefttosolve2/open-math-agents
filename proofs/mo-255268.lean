import OMAStatements.S_mo_255268

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have hI : (∫ t in (0:ℝ)..(2 * Real.pi), (Real.cos t) ^ 4) = 3 * Real.pi / 4 := by
    have h := integral_cos_pow (a := 0) (b := 2 * Real.pi) (n := 2)
    norm_num at h
    rw [h]
    ring
  refine ⟨hI, fun C hC => ?_⟩
  rw [hI] at hC
  nlinarith [Real.pi_pos]
