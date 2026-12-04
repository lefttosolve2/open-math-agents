import OMAStatements.S_mo_181824

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hn : 0 < ‖a - b‖ := norm_pos_iff.mpr hd
  have key : inner ℝ (a - b) (‖a - b‖⁻¹ • (a - b)) = ‖a - b‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hn.ne',
      one_mul]
  have hu : ‖‖a - b‖⁻¹ • (a - b)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  rw [inner_sub_left] at key
  refine ⟨fun x => by rw [inner_sub_left, sub_pos], ⟨‖a - b‖⁻¹ • (a - b), hu, ?_⟩,
    ⟨-(‖a - b‖⁻¹ • (a - b)), by rw [norm_neg]; exact hu, ?_⟩⟩
  · show inner ℝ b _ < inner ℝ a _
    linarith
  · rw [inner_neg_right, inner_neg_right]
    linarith
