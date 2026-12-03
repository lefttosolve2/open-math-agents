import OMAStatements.S_mo_354730

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by norm_num, fun s t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [neg_add, Real.exp_add]
  · have h1 : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t := h1.exp
    simpa using h2
  · refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_lt_one_iff]
    linarith
