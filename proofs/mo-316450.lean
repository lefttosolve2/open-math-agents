import OMAStatements.S_mo_316450
theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  refine ⟨by decide, fun c h => not_lt.1 fun hc => ?_⟩
  have h1 : Real.exp (-c) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)] at h1
  linarith
