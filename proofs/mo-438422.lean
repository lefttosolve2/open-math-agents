import OMAStatements.S_mo_438422

-- Problem: mo-438422
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hc : 0 < (Real.sqrt (4*Real.pi*t))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hpos : 0 < OMA.S_mo_438422.G t (x+y) := mul_pos hc (Real.exp_pos _)
  refine ⟨?_, by linarith⟩
  have hsq : -((x+y)^2) ≤ -((x-y)^2) := by nlinarith [mul_pos hx hy]
  have hle : Real.exp (-((x+y)^2)/(4*t)) ≤ Real.exp (-((x-y)^2)/(4*t)) := by
    apply Real.exp_le_exp.2
    first | exact (div_le_div_iff_of_pos_right (by positivity)).2 hsq | exact div_le_div_of_nonneg_right hsq (by positivity) | gcongr
  have h5 := mul_le_mul_of_nonneg_left hle hc.le
  show 0 ≤ (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-((x-y)^2)/(4*t)) - (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-((x+y)^2)/(4*t))
  linarith
