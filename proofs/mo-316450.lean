import OMAStatements.S_mo_316450

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  constructor
  · decide
  · intro c hc
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    rw [Real.exp_neg] at hc
    have h : (1:ℝ) ≤ 2 / Real.exp c := by simpa [div_eq_mul_inv] using hc
    simpa using (le_div_iff₀ (Real.exp_pos c)).mp h
