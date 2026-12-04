import OMAStatements.S_mo_109471

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  let v : H := (c / ‖b‖ ^ 2) • b
  change inner ℝ b v = c ∧ (inner ℝ b x = c → ‖x‖ ^ 2 = ‖v‖ ^ 2 + ‖x - v‖ ^ 2)
  have hb_sq : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hv : inner ℝ b v = c := by
    change inner ℝ b ((c / ‖b‖ ^ 2) • b) = c
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ c hb_sq]
  refine ⟨hv, ?_⟩
  intro hx
  have hb_orth : inner ℝ b (x - v) = 0 := by
    rw [inner_sub_right, hx, hv, sub_self]
  have hv_orth : inner ℝ v (x - v) = 0 := by
    change inner ℝ ((c / ‖b‖ ^ 2) • b) (x - v) = 0
    rw [real_inner_smul_left, hb_orth, mul_zero]
  have hadd : v + (x - v) = x := by rw [add_comm, sub_add_cancel]
  simpa only [hadd, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hv_orth
