import OMAStatements.S_mo_356183

open OMA.S_mo_356183

theorem OMA.solution : type_of% @OMA.S_mo_356183.main := by
  intro c₁ c₂ u v _ hc _ _
  delta objective
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (Real.exp_pos u) (mul_pos (sub_pos.mpr hc) (sub_pos.mpr (Real.exp_lt_exp.mpr (lt_add_one v))))]
