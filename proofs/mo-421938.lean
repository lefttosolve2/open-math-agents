import OMAStatements.S_mo_421938

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  dsimp only
  constructor
  · simp
  · have ht4 : 0 < 4 * t := by positivity
    have he : -(x + y) ^ 2 / (4 * t) < -(x - y) ^ 2 / (4 * t) := by
      apply (div_lt_div_iff_of_pos_right ht4).2
      nlinarith
    have hd : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.2 (by positivity)
    exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 he)) hd