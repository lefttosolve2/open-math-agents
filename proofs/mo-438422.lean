import OMAStatements.S_mo_438422

open OMA.S_mo_438422 in
theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hd : 0 < 4 * t := by positivity
  have hc : 0 < Real.sqrt (4 * Real.pi * t) := by positivity
  have he : -((x + y) ^ 2) / (4 * t) ≤ -((x - y) ^ 2) / (4 * t) := by
    apply div_le_div_of_nonneg_right _ hd.le
    nlinarith [mul_pos hx hy]
  have hp : 0 < G t (x + y) := mul_pos (inv_pos.2 hc) (Real.exp_pos _)
  refine ⟨sub_nonneg.2 ?_, sub_lt_self _ hp⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 he) (inv_nonneg.2 hc.le)
