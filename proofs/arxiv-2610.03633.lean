import OMAStatements.S_arxiv_2610_03633

open scoped InnerProductSpace NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hmono hlip y₀ yt hy₀ hyt a a' ha ha'
  have hyt_eq : ∀ b, gy (yt b) = -(t • b) := fun b =>
    eq_neg_of_add_eq_zero_left (hyt b)
  have hCf_nn : 0 ≤ Cf := le_trans (norm_nonneg a) ha
  have hbound1 : ‖yt a - y₀‖ ≤ t * Cf / μ := by
    have h1 : μ * ‖yt a - y₀‖ ^ 2 ≤ t * Cf * ‖yt a - y₀‖ := calc
      μ * ‖yt a - y₀‖ ^ 2 ≤ ⟪gy (yt a) - gy y₀, yt a - y₀⟫_ℝ := hmono (yt a) y₀
      _ = ⟪-(t • a), yt a - y₀⟫_ℝ := by rw [hyt_eq a, hy₀, sub_zero]
      _ ≤ ‖-(t • a)‖ * ‖yt a - y₀‖ := real_inner_le_norm _ _
      _ = t * ‖a‖ * ‖yt a - y₀‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
      _ ≤ t * Cf * ‖yt a - y₀‖ := by
          gcongr
    by_cases h0 : ‖yt a - y₀‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖yt a - y₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [le_div_iff₀ hμ]
      nlinarith
  have hbound2 : ‖yt a - yt a'‖ ≤ (t / μ) * ‖a - a'‖ := by
    have h1 : μ * ‖yt a - yt a'‖ ^ 2 ≤ t * ‖a - a'‖ * ‖yt a - yt a'‖ := calc
      μ * ‖yt a - yt a'‖ ^ 2 ≤ ⟪gy (yt a) - gy (yt a'), yt a - yt a'⟫_ℝ := hmono (yt a) (yt a')
      _ = ⟪-(t • (a - a')), yt a - yt a'⟫_ℝ := by
          rw [hyt_eq a, hyt_eq a']
          congr 1
          rw [smul_sub]
          abel
      _ ≤ ‖-(t • (a - a'))‖ * ‖yt a - yt a'‖ := real_inner_le_norm _ _
      _ = t * ‖a - a'‖ * ‖yt a - yt a'‖ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    by_cases h0 : ‖yt a - yt a'‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖yt a - yt a'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : μ * ‖yt a - yt a'‖ ≤ t * ‖a - a'‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      linarith
  refine ⟨hbound1, hbound2, ?_⟩
  dsimp only
  have hsub : fx + t⁻¹ • (gx (yt a) - gx y₀) - (fx + t⁻¹ • (gx (yt a') - gx y₀)) =
      t⁻¹ • (gx (yt a) - gx (yt a')) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht))]
  have hgx : ‖gx (yt a) - gx (yt a')‖ ≤ (L : ℝ) * ‖yt a - yt a'‖ := by
    simpa [dist_eq_norm] using hlip.dist_le_mul (yt a) (yt a')
  calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖
      ≤ t⁻¹ * ((L : ℝ) * ‖yt a - yt a'‖) :=
        mul_le_mul_of_nonneg_left hgx (inv_nonneg.mpr (le_of_lt ht))
    _ ≤ t⁻¹ * ((L : ℝ) * ((t / μ) * ‖a - a'‖)) := by
        gcongr
    _ = ((L : ℝ) / μ) * ‖a - a'‖ := by
        field_simp [ne_of_gt ht, ne_of_gt hμ]
