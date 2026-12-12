import OMAStatements.S_mo_421938
theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  dsimp only
  refine ⟨by simp, div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr ?_)) (Real.sqrt_pos.mpr (by positivity))⟩
  rw [div_lt_div_iff_of_pos_right (by linarith : 0 < 4 * t)]
  nlinarith
