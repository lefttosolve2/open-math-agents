import OMAStatements.S_mo_181824

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have h (x : EuclideanSpace ℝ (Fin 3)) :
      inner ℝ (a - b) x = inner ℝ a x - inner ℝ b x := inner_sub_left _ _ _
  let d := a - b
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  let p := ‖d‖⁻¹ • d
  have hp : ‖p‖ = 1 := by
    dsimp [p]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
  have hpos : 0 < inner ℝ d p := by
    dsimp [p]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  refine ⟨fun x => by rw [h x, sub_pos], ⟨p, hp, ?_⟩, ⟨-p, by simpa using hp, ?_⟩⟩
  · change 0 < inner ℝ (a - b) p at hpos
    rwa [h p, sub_pos] at hpos
  · have hn : inner ℝ d (-p) < 0 := by simpa using neg_lt_zero.mpr hpos
    change inner ℝ (a - b) (-p) < 0 at hn
    rwa [h (-p), sub_neg] at hn
