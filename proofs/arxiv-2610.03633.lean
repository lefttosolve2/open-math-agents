import OMAStatements.S_arxiv_2610_03633

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hmono hgx y₀ yt hy₀ hyt a a' ha _
  dsimp only
  have lower (y z b b' : Y) (hy : gy y + t • b = 0) (hz : gy z + t • b' = 0) :
      ‖y - z‖ ≤ t / μ * ‖b - b'‖ := by
    have hdiff : gy y - gy z = -(t • (b - b')) := by
      rw [eq_neg_of_add_eq_zero_left hy, eq_neg_of_add_eq_zero_left hz, smul_sub]
      abel
    have hbound := (hmono y z).trans (real_inner_le_norm (gy y - gy z) (y - z))
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht, pow_two] at hbound
    by_cases h : y = z
    · simpa [h] using (show 0 ≤ t / μ * ‖b - b'‖ by positivity)
    · have hnorm : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have hcancel : μ * ‖y - z‖ ≤ t * ‖b - b'‖ :=
        le_of_mul_le_mul_right (by simpa only [mul_assoc] using hbound) hnorm
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hμ).2 (by simpa only [mul_comm μ] using hcancel)
  have hmove := lower (yt a) y₀ a 0 (hyt a) (by simpa using hy₀)
  have htilt := lower (yt a) (yt a') a a' (hyt a) (hyt a')
  have houter := hgx.dist_le_mul (yt a) (yt a')
  rw [dist_eq_norm, dist_eq_norm] at houter
  refine ⟨?_, htilt, ?_⟩
  · rw [sub_zero, div_mul_eq_mul_div] at hmove
    exact hmove.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha ht.le) hμ.le)
  · have hd :
        (fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀)) =
          t⁻¹ • (gx (yt a) - gx (yt a')) := by
      simp only [smul_sub]
      abel
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    calc
      _ ≤ t⁻¹ * ((L : ℝ) * (t / μ * ‖a - a'‖)) :=
        mul_le_mul_of_nonneg_left
          (houter.trans (mul_le_mul_of_nonneg_left htilt L.coe_nonneg))
          (inv_nonneg.mpr ht.le)
      _ = _ := by field_simp [ne_of_gt ht, ne_of_gt hμ]
