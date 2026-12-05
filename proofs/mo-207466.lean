import OMAStatements.S_mo_207466

private noncomputable def halfLineHomeo :
    Set.Ioi (0 : ℝ) ≃ₜ Set.Ioo (-1 : ℝ) 1 where
  toFun x := ⟨(x.val - 1) / (x.val + 1), by
    have hx : 0 < x.val := x.property
    have hden : 0 < x.val + 1 := by linarith
    exact ⟨(lt_div_iff₀ hden).mpr (by linarith),
      (div_lt_iff₀ hden).mpr (by linarith)⟩⟩
  invFun y := ⟨(1 + y.val) / (1 - y.val), by
    have hl : -1 < y.val := y.property.1
    have hr : y.val < 1 := y.property.2
    exact div_pos (by simpa [add_comm] using add_lt_add_left hl 1) (sub_pos.mpr hr)⟩
  left_inv x := by
    apply Subtype.ext
    have hx : 0 < x.val := x.property
    have hden : x.val + 1 ≠ 0 := by linarith
    dsimp
    field_simp
    ring
  right_inv y := by
    apply Subtype.ext
    have hy := y.property.2
    have hden : 1 - y.val ≠ 0 := by linarith
    dsimp
    field_simp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (continuous_subtype_val.sub continuous_const).div
      (continuous_subtype_val.add continuous_const) ?_
    intro x
    have hx : 0 < x.val := x.property
    linarith
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine (continuous_const.add continuous_subtype_val).div
      (continuous_const.sub continuous_subtype_val) ?_
    intro y
    have hy := y.property.2
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  rw [Real.ball_zero_eq_Ioo]
  refine ⟨Set.Ioi 0, id, contDiff_id, rfl, ?_, ⟨halfLineHomeo⟩, ?_⟩
  · intro x _
    simp
  · rintro ⟨f, K, hK, _, hf⟩
    let x : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
    let y : Set.Ioi (0 : ℝ) := ⟨2 * K + 2, by change 0 < 2 * K + 2; linarith⟩
    have hdist : dist x y = 2 * K + 1 := by
      change |(1 : ℝ) - (2 * K + 2)| = _
      rw [abs_of_neg (by linarith)]
      ring
    have hsmall : dist (f x) (f y) ≤ 2 := by
      have hx := (f x).property
      have hy := (f y).property
      change |(f x).val - (f y).val| ≤ 2
      exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have h := (hf x y).1.trans (mul_le_mul_of_nonneg_left hsmall hK.le)
    rw [hdist] at h
    linarith
