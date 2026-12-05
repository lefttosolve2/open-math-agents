import OMAStatements.S_mo_396056

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  have hhalf : 0 < ε / 2 := div_pos hε (by norm_num)
  refine ⟨ε / 2, hhalf, by linarith, ?_⟩
  intro x hlower _
  have hx : x ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hlower
    exact (not_lt_of_ge hhalf.le) hlower
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · simp [deriv_abs_neg hneg]
  · simp [deriv_abs_pos hpos]
