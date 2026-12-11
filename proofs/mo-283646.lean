import OMAStatements.S_mo_283646

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := fun t x => by
  have : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by ext; simp
  simp [this]
  norm_num
