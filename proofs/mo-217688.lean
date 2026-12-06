import OMAStatements.S_mo_217688

theorem OMA.solution : type_of% @OMA.S_mo_217688.main := by
  intro z σ hz hσ
  have hm : StrictMono (fun x : ℝ => 1 / (1 + Real.exp (- (z*x) / σ))) := by
    intro x y hxy
    have he : -(z*y) / σ < -(z*x) / σ := by
      apply (div_lt_div_iff_of_pos_right hσ).2
      nlinarith
    have hexp := Real.exp_lt_exp.mpr he
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  exact ⟨hm, fun x => ⟨x+1, hm (by linarith)⟩⟩