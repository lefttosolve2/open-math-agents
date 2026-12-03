import OMAStatements.S_arxiv_2605_06845

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM hxy hex
  have hlogx : 1 / M ≤ Real.log x := by
    rw [← Real.log_exp (1 / M)]
    exact Real.log_le_log (Real.exp_pos _) hex
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlogx
  have hMl : 1 ≤ M * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlogx hM.le
    rwa [mul_one_div_cancel hM.ne'] at this
  rw [div_le_iff₀ (by positivity)]
  by_contra hcon
  push Not at hcon
  have hyx : y < x := by nlinarith
  have hlog : Real.log y < Real.log x := Real.log_lt_log hy hyx
  have : M * y * Real.log y < M * y * Real.log x :=
    mul_lt_mul_of_pos_left hlog (by positivity)
  nlinarith
