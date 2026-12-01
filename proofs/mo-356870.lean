import OMAStatements.S_mo_356870

open MeasureTheory Filter
open scoped BigOperators Topology RealInnerProductSpace

open OMA.S_mo_356870

namespace C3Fourier

theorem frequencyLowerBound {d : ℕ} (hd : 0 < d) (μ : Measure (Vec d))
    [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    ∃ ω : Vec d, ‖ω‖ = Real.sqrt d ∧ (1 / 2 : ℝ) ≤ ‖charFun μ ω‖ := by
  classical
  let M (i : Fin d) := ∫ x : Vec d, (x i) ^ 2 ∂μ
  have hnormInt : Integrable (fun x : Vec d => ‖x‖ ^ 2) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (show Continuous (fun x : Vec d => ‖x‖ ^ 2) by fun_prop).aestronglyMeasurable
    · filter_upwards [hs] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg x]
  have hiInt (i : Fin d) : Integrable (fun x : Vec d => (x i) ^ 2) μ := by
    apply hnormInt.mono'
    · exact (show Continuous (fun x : Vec d => (x i) ^ 2) by fun_prop).aestronglyMeasurable
    · filter_upwards [] with x
      rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hSum : ∑ i, M i ≤ 1 := by
    unfold M
    rw [← integral_finsetSum _ (fun i _ => hiInt i)]
    simp_rw [← EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∫ _ : Vec d, (1 : ℝ) ∂μ := by
        apply integral_mono_ae hnormInt (integrable_const 1)
        filter_upwards [hs] with x hx
        nlinarith [norm_nonneg x]
      _ = 1 := by simp
  obtain ⟨i, hi⟩ : ∃ i, M i ≤ (d : ℝ)⁻¹ := by
    by_contra! H
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hsumLt : (∑ _i : Fin d, (d : ℝ)⁻¹) < ∑ i, M i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => H i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity : (d : ℝ) ≠ 0)] at hsumLt
    linarith
  let R := Real.sqrt (d : ℝ)
  let ω : Vec d := EuclideanSpace.single i R
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hω : ‖ω‖ = Real.sqrt d := by simp [ω, R, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨ω, hω, ?_⟩
  let wave (x : Vec d) := Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * Complex.I)
  have hwInt : Integrable wave μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (show Continuous wave by dsimp [wave]; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall (fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hcos (x : Vec d) : (wave x).re = Real.cos (R * x i) := by
    simp [wave, ω, EuclideanSpace.inner_single_right, Complex.exp_re, Complex.mul_re,
      Complex.mul_im]
  have hcosInt : Integrable (fun x : Vec d => Real.cos (R * x i)) μ := by
    have hwi : Integrable (fun x => (wave x).re) μ := hwInt.re
    simpa only [hcos] using hwi
  have hpolyInt : Integrable (fun x : Vec d => (R * x i) ^ 2 / 2) μ := by
    simpa only [mul_pow, div_eq_mul_inv] using ((hiInt i).const_mul (R ^ 2)).mul_const (2⁻¹ : ℝ)
  have hint : (∫ x : Vec d, (1 - (R * x i) ^ 2 / 2) ∂μ) ≤
      (charFun μ ω).re := by
    change _ ≤ RCLike.re (∫ x, wave x ∂μ)
    rw [← integral_re hwInt]
    simp_rw [show ∀ x, RCLike.re (wave x) = Real.cos (R * x i) from hcos]
    exact integral_mono ((integrable_const 1).sub hpolyInt) hcosInt
      (fun x => Real.one_sub_sq_div_two_le_cos)
  have hev : (∫ x : Vec d, (1 - (R * x i) ^ 2 / 2) ∂μ) = 1 - (d : ℝ) * M i / 2 := by
    rw [integral_sub (integrable_const 1) hpolyInt, integral_div]
    simp_rw [mul_pow, integral_const_mul]
    simp [R, Real.sq_sqrt (Nat.cast_nonneg d), M]
  have hmoment : (d : ℝ) * M i ≤ 1 := by
    calc
      _ ≤ (d : ℝ) * (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have he : (1 / 2 : ℝ) ≤ (charFun μ ω).re := by linarith
  exact he.trans (Complex.re_le_norm _)

theorem noDecay {D : ℕ} {μ : (d : ℕ) → Measure (Vec d)} {R : ℕ → ℝ} {g : ℝ → ℝ}
    (hμ : UnitBallProbabilities D μ) (hR : ∀ᶠ d in atTop, R d ≤ Real.sqrt (d : ℝ))
    (hg : Tendsto g atTop (𝓝 0)) : ¬DecayBound D μ R g := by
  intro hbound
  have hsqrt : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall : ∀ᶠ d : ℕ in atTop, g (Real.sqrt (d : ℝ)) < 1 / 2 :=
    (hg.comp hsqrt).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨d, hdD, hd₁, hrd, hgd⟩ := ((eventually_ge_atTop D).and
    ((eventually_ge_atTop 1).and (hR.and hsmall))).exists
  obtain ⟨hprob, hsupport⟩ := hμ d hdD
  obtain ⟨ω, hω, hlo⟩ := frequencyLowerBound (by omega : 0 < d) (μ d) hsupport
  have hi := hbound d hdD ω (by simpa only [hω] using hrd)
  rw [hω] at hi
  linarith

theorem exponentialLimit (C : ℝ) : Tendsto (StretchedExponential C) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_rpow_atTop (by norm_num : 0 < (99 / 100 : ℝ)))).const_mul C
  change Tendsto (fun t : ℝ => C * Real.exp (-(t ^ (99 / 100 : ℝ)))) atTop (𝓝 0)
  simpa only [Function.comp_def, mul_zero] using h

end C3Fourier

open C3Fourier in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356870.main) := by
  rintro (⟨D, μ, C, _, hp, hd⟩ | ⟨D, μ, C, K, _, hK, hp, hd⟩ |
    ⟨D, μ, R, hp, _, hr, hd⟩)
  · exact noDecay hp (Eventually.of_forall (fun d => Real.sqrt_nonneg _))
      (exponentialLimit C) hd
  · apply noDecay hp _ (exponentialLimit C) hd
    have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).bound
      (inv_pos.mpr hK)
    have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
    filter_upwards [h'] with d hd
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _),
      ← Real.sqrt_eq_rpow] at hd
    calc
      _ ≤ K * ‖Real.log (d : ℝ)‖ := mul_le_mul_of_nonneg_left (le_abs_self _) hK.le
      _ ≤ K * (K⁻¹ * Real.sqrt (d : ℝ)) := mul_le_mul_of_nonneg_left hd hK.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
  · obtain ⟨C, _, hbound⟩ := hd 1 (by decide)
    have hcut : ∀ᶠ d : ℕ in atTop, R d ≤ Real.sqrt (d : ℝ) := by
      simpa only [Real.sqrt_eq_rpow] using hr (1 / 2) (by norm_num)
    apply noDecay hp hcut _ hbound
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul C)
