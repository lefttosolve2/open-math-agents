import OMAStatements.S_mo_438422

open OMA.S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hsqrt : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hGpos : 0 < G t (x + y) := by
    unfold G
    exact mul_pos hsqrt (Real.exp_pos _)
  have hexp_lt : Real.exp (-((x + y) ^ 2) / (4 * t)) < Real.exp (-((x - y) ^ 2) / (4 * t)) := by
    apply Real.exp_lt_exp.mpr
    apply div_lt_div_of_pos_right _ (by linarith)
    nlinarith
  have hlt : G t (x + y) < G t (x - y) := by
    unfold G
    exact mul_lt_mul_of_pos_left hexp_lt hsqrt
  exact ⟨by linarith, by linarith⟩
