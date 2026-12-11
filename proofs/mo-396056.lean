import OMAStatements.S_mo_396056
theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, fun x hx _ => ?_⟩
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; rw [abs_zero] at hx; linarith) with h | h
  · rw [deriv_abs_neg h]; norm_num
  · rw [deriv_abs_pos h]; norm_num
