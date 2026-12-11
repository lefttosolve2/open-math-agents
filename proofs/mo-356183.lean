import OMAStatements.S_mo_356183

open OMA.S_mo_356183 in
theorem OMA.solution : type_of% @OMA.S_mo_356183.main := fun c₁ c₂ u v _ hc _ _ => by
  have := mul_pos (Real.exp_pos u) (mul_pos (sub_pos.2 hc) (sub_pos.2 (Real.exp_lt_exp.2 (lt_add_one v))))
  unfold objective
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [this]
