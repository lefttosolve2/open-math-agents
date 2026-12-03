import OMAStatements.S_arxiv_2610_03633

open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ ht hmono hL y₀ yt hy0 hyt a a' ha ha' hfun
  have gen : ∀ y z v : Y, gy y - gy z = -(t • v) → ‖y - z‖ ≤ t / μ * ‖v‖ := by
    intro y z v e
    have h := hmono y z
    rw [e, inner_neg_left, real_inner_smul_left] at h
    have hab := abs_real_inner_le_norm v (y - z)
    have h3 : -(inner ℝ v (y - z)) ≤ ‖v‖ * ‖y - z‖ := le_trans (neg_le_abs _) hab
    have h4 : μ * ‖y - z‖ ^ 2 ≤ t * (‖v‖ * ‖y - z‖) := by nlinarith
    rcases eq_or_lt_of_le (norm_nonneg (y - z)) with h0 | hpos
    · rw [← h0]; positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      have : μ * ‖y - z‖ ≤ t * ‖v‖ := by
        by_contra hc
        push Not at hc
        nlinarith
      linarith
  have hgy : ∀ b, gy (yt b) = -(t • b) := fun b => eq_neg_of_add_eq_zero_left (hyt b)
  have key : ‖yt a - yt a'‖ ≤ t / μ * ‖a - a'‖ := by
    apply gen
    rw [hgy, hgy, smul_sub]
    abel
  refine ⟨?_, key, ?_⟩
  · have := gen (yt a) y₀ a (by rw [hgy, hy0, sub_zero])
    calc ‖yt a - y₀‖ ≤ t / μ * ‖a‖ := this
      _ ≤ t / μ * Cf := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = t * Cf / μ := by ring
  · have e : hfun a - hfun a' = t⁻¹ • (gx (yt a) - gx (yt a')) := by
      simp only [hfun, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    have hl := hL.norm_sub_le (yt a) (yt a')
    calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖ ≤ t⁻¹ * (L * ‖yt a - yt a'‖) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ t⁻¹ * (L * (t / μ * ‖a - a'‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key L.2) (by positivity)
      _ = (L : ℝ) / μ * ‖a - a'‖ := by field_simp
