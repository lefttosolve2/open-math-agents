import OMAStatements.S_arxiv_1912_08734

open OMA.S_arxiv_1912_08734

namespace OMA.P_arxiv_1912_08734

lemma fval (τ ω : ℝ) :
    ‖Complex.exp (-(Complex.I * (τ : ℂ) * (ω : ℂ))) - 1‖ = 2 * |Real.sin (τ * ω / 2)| := by
  have e : -(Complex.I * (τ : ℂ) * (ω : ℂ)) = Complex.I * ((-(τ * ω) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, neg_div,
    Real.sin_neg, abs_neg]
  norm_num

lemma abs_sin_eq (x : ℝ) (hx : |x| ≤ Real.pi) : |Real.sin x| = Real.sin |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by rwa [abs_of_nonneg h] at hx))]
  · rw [abs_of_neg h] at hx ⊢
    have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -x) hx
    rw [Real.sin_neg] at this ⊢
    rw [abs_of_nonpos (by linarith)]

lemma bdd (τb ω : ℝ) : BddAbove ((fun τ : ℝ =>
    ‖Complex.exp (-(Complex.I * (τ : ℂ) * (ω : ℂ))) - 1‖) '' Set.Icc 0 τb) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨τ, _, rfl⟩
  simp only
  rw [fval]
  have := Real.abs_sin_le_one (τ * ω / 2)
  linarith

end OMA.P_arxiv_1912_08734

open OMA.P_arxiv_1912_08734 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_08734.main := by
  intro ω τb hτb
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold phi
    apply IsGreatest.csSup_eq
    refine ⟨⟨τb, ⟨hτb, le_rfl⟩, fval τb ω⟩, ?_⟩
    rintro _ ⟨τ, ⟨h0, h1⟩, rfl⟩
    simp only
    rw [fval]
    have hb : |τb * ω / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_two, mul_comm]; linarith
    have ht : |τ * ω / 2| ≤ |τb * ω / 2| := by
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hτb]
      gcongr
    rw [abs_sin_eq _ (by linarith [Real.pi_pos]), abs_sin_eq _ (by linarith [Real.pi_pos])]
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := |τ * ω / 2|) (y := |τb * ω / 2|)
      (by linarith [abs_nonneg (τ * ω / 2), Real.pi_pos]) hb ht
    linarith
  · intro h
    unfold phi
    have hω : ω ≠ 0 := by
      rintro rfl; simp at h; linarith [Real.pi_pos]
    have hωpos : 0 < |ω| := abs_pos.mpr hω
    apply IsGreatest.csSup_eq
    refine ⟨⟨Real.pi / |ω|, ⟨by positivity, ?_⟩, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hωpos]
      rw [abs_mul, abs_of_nonneg hτb] at h
      linarith
    · simp only
      rw [fval]
      rcases lt_or_gt_of_ne hω with hneg | hpos
      · rw [abs_of_neg hneg]
        have : Real.pi / -ω * ω / 2 = -(Real.pi / 2) := by field_simp
        rw [this, Real.sin_neg, Real.sin_pi_div_two]; norm_num
      · rw [abs_of_pos hpos]
        have : Real.pi / ω * ω / 2 = Real.pi / 2 := by field_simp
        rw [this, Real.sin_pi_div_two]; norm_num
    · rintro _ ⟨τ, _, rfl⟩
      simp only
      rw [fval]
      have := Real.abs_sin_le_one (τ * ω / 2)
      linarith
  · intro τ₁ h0 h1
    unfold phi
    apply csSup_le_csSup (bdd τb ω)
    · exact ⟨_, ⟨0, ⟨le_rfl, h0⟩, rfl⟩⟩
    · exact Set.image_mono (Set.Icc_subset_Icc le_rfl h1)
