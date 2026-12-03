import OMAStatements.S_arxiv_2610_03633

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hm hL y₀ yt h₀ he a a' ha ha'
  have hbound (y z : Y) : μ * ‖y-z‖ ≤ ‖gy y - gy z‖ := by
    by_cases hz : ‖y-z‖ = 0
    · rw [hz,mul_zero]
      exact norm_nonneg _
    · have hdist : 0 < ‖y-z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      apply (mul_le_mul_iff_right₀ hdist).mp
      calc
        _ = μ * ‖y-z‖^2 := by ring
        _ ≤ _ := (hm y z).trans (by simpa only [mul_comm] using real_inner_le_norm (gy y-gy z) (y-z))
  have hgy (b : Y) : gy (yt b) = -(t • b) := eq_neg_of_add_eq_zero_left (he b)
  have hone : ‖yt a-y₀‖ ≤ t*Cf/μ := by
    have h := hbound (yt a) y₀
    rw [hgy,h₀,sub_zero,norm_neg,norm_smul,Real.norm_of_nonneg ht.le] at h
    exact (le_div_iff₀ hμ).mpr (by
      rw [mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left ha ht.le))
  have htwo : ‖yt a-yt a'‖ ≤ (t/μ)*‖a-a'‖ := by
    have h := hbound (yt a) (yt a')
    rw [hgy a,hgy a',show -(t • a) - -(t • a') = -(t • (a-a')) by module,
      norm_neg,norm_smul,Real.norm_of_nonneg ht.le] at h
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hμ).mpr (by simpa [mul_comm] using h)
  refine ⟨hone,htwo,?_⟩
  dsimp only
  rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr ht).le]
  have hl : ‖gx (yt a)-gx (yt a')‖ ≤ (L : ℝ)*‖yt a-yt a'‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul (yt a) (yt a')
  calc
    _ ≤ t⁻¹ * ((L : ℝ)*‖yt a-yt a'‖) :=
      mul_le_mul_of_nonneg_left hl (inv_pos.mpr ht).le
    _ ≤ t⁻¹ * ((L : ℝ)*((t/μ)*‖a-a'‖)) := by gcongr
    _ = _ := by field_simp [ht.ne',hμ.ne']
