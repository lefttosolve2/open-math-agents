import OMAStatements.S_mo_109471

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  let v := (c / ‖b‖ ^ 2) • b
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hv : inner ℝ b v = c := by
    dsimp [v]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨hv, fun hx => ?_⟩
  have hz : inner ℝ v (x - v) = 0 := by
    change inner ℝ ((c / ‖b‖ ^ 2) • b) (x - v) = 0
    rw [real_inner_smul_left, inner_sub_right, hx, hv, sub_self, mul_zero]
  have he : x = v + (x - v) := by abel
  calc
    ‖x‖ ^ 2 = ‖v + (x - v)‖ ^ 2 := congrArg (fun y : H => ‖y‖ ^ 2) he
    _ = ‖v‖ ^ 2 + ‖x - v‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hz
