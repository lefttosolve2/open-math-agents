import OMAStatements.S_mo_354730

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, fun s t => by rw [neg_add, Real.exp_add], fun t => ?_, fun t ht => ⟨Real.exp_pos _, ?_⟩⟩
  · exact ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  · calc Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
