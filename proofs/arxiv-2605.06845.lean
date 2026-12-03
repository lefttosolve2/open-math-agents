import OMAStatements.S_arxiv_2605_06845

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM h hlarge
  have hlog : 1/M ≤ Real.log x := by
    have he := Real.log_le_log (Real.exp_pos (1/M)) hlarge
    simpa using he
  have hd : 0 < M*Real.log x := by
    have hh : 0 < 1/M := by positivity
    exact mul_pos hM (hh.trans_le hlog)
  apply (div_le_iff₀ hd).mpr
  rcases le_total x y with hxy | hyx
  · have hone : 1 ≤ M*Real.log x := by
      have := (div_le_iff₀ hM).mp hlog
      linarith
    exact hxy.trans (le_mul_of_one_le_right hy.le hone)
  · have hlogs := Real.log_le_log hy hyx
    calc
      x ≤ M*y*Real.log y := h
      _ ≤ M*y*Real.log x := mul_le_mul_of_nonneg_left hlogs (mul_nonneg hM.le hy.le)
      _ = y*(M*Real.log x) := by ring
