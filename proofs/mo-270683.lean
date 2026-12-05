import OMAStatements.S_mo_270683

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  have ha' : 0 < a := by linarith
  refine ⟨fun x y h => sub_lt_sub_right (mul_lt_mul_of_pos_left h ha') _, ?_, ?_⟩
  · intro x hx
    have := mul_le_mul_of_nonneg_left hx ha'.le
    have := Real.sqrt_nonneg x
    constructor <;> [nlinarith; constructor <;> linarith]
  · have h : Tendsto (fun x : ℝ => a - x⁻¹) atTop (nhds (a - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    apply (by simpa using h : Tendsto (fun x : ℝ => a - x⁻¹) atTop (nhds a)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
