import OMAStatements.S_mo_181824

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hv : a-b ≠ 0 := sub_ne_zero.mpr hab
  have hn : 0 < ‖a-b‖ := norm_pos_iff.mpr hv
  let x := (‖a-b‖⁻¹ : ℝ) • (a-b)
  have hx : ‖x‖ = 1 := by
    simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), ne_of_gt hn]
  have hi : 0 < inner ℝ (a-b) x := by
    simp only [x, inner_smul_right]
    exact mul_pos (inv_pos.mpr hn) (real_inner_self_pos.mpr hv)
  have hcmp : inner ℝ b x < inner ℝ a x := by
    rw [inner_sub_left] at hi
    linarith
  constructor
  · intro y; rw [inner_sub_left]; constructor <;> intro h <;> linarith
  constructor
  · exact ⟨x, hx, hcmp⟩
  · refine ⟨-x, by simpa using hx, ?_⟩
    simp only [inner_neg_right]
    linarith