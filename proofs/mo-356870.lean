import OMAStatements.S_mo_356870
import Mathlib

open MeasureTheory Filter OMA.S_mo_356870

theorem lowerL (d : ℕ) (hd : 0 < d) (μ : Measure (Vec d)) (hp : IsProbabilityMeasure μ)
    (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    ∃ ω : Vec d, ‖ω‖ = Real.sqrt d ∧ 1 / 2 ≤ ‖charFun μ ω‖ := by
  have hcoord : ∀ i : Fin d, Continuous (fun x : Vec d => x i) := fun i => by fun_prop
  have hb : ∀ᵐ x ∂μ, ∀ i : Fin d, |x i| ≤ 1 := by
    filter_upwards [hs] with x hx i
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    linarith
  have hint : ∀ i : Fin d, Integrable (fun x : Vec d => (x i) ^ 2) μ := by
    intro i
    refine Integrable.of_bound ((hcoord i).pow 2).aestronglyMeasurable 1 ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    have := hx i
    have h0 : 0 ≤ |x i| := abs_nonneg _
    nlinarith
  have hsum : ∑ i : Fin d, ∫ x, (x i) ^ 2 ∂μ ≤ 1 := by
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    have h1 : ∀ x : Vec d, ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq]
      simp
    simp_rw [h1]
    calc ∫ x, ‖x‖ ^ 2 ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := by
          apply integral_mono_ae
          · have : ∀ᵐ x ∂μ, ‖(‖x‖ ^ 2)‖ ≤ 1 := by
              filter_upwards [hs] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              nlinarith [norm_nonneg x]
            exact Integrable.of_bound (by fun_prop : Continuous (fun x : Vec d => ‖x‖ ^ 2)).aestronglyMeasurable 1 this
          · exact integrable_const _
          · filter_upwards [hs] with x hx
            nlinarith [norm_nonneg x]
      _ = 1 := by simp
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hne
    (f := fun i : Fin d => ∫ x, (x i) ^ 2 ∂μ) (g := fun _ => 1 / (d : ℝ))
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_one_div_cancel (by exact_mod_cast hd.ne')]
        exact hsum)
  refine ⟨Real.sqrt d • EuclideanSpace.single i (1 : ℝ), ?_, ?_⟩
  · rw [norm_smul]; simp
  · have hinner : ∀ x : Vec d, inner ℝ x (Real.sqrt d • EuclideanSpace.single i (1 : ℝ)) =
        Real.sqrt d * x i := by
      intro x
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    have hI : Integrable (fun x : Vec d => Complex.exp (((inner ℝ x (Real.sqrt d • EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) * Complex.I)) μ := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
      · exact (by fun_prop : Continuous (fun x : Vec d => Complex.exp (((inner ℝ x (Real.sqrt d • EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) * Complex.I))).aestronglyMeasurable
      · rw [Complex.norm_exp_ofReal_mul_I]
    have hre : (charFun μ (Real.sqrt d • EuclideanSpace.single i (1 : ℝ))).re =
        ∫ x, Real.cos (Real.sqrt d * x i) ∂μ := by
      rw [charFun_apply]
      have h := integral_re hI
      simp only [RCLike.re_to_complex] at h
      rw [← h]
      congr 1
      ext x
      rw [hinner, Complex.exp_ofReal_mul_I_re]
    have hcosI : Integrable (fun x : Vec d => Real.cos (Real.sqrt d * x i)) μ :=
      Integrable.of_bound (by fun_prop : Continuous (fun x : Vec d => Real.cos (Real.sqrt d * x i))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hlow : ∫ x, (1 - (d : ℝ) * (x i) ^ 2 / 2) ∂μ ≤ ∫ x, Real.cos (Real.sqrt d * x i) ∂μ := by
      apply integral_mono
      · exact (integrable_const _).sub (((hint i).const_mul (d : ℝ)).div_const 2)
      · exact hcosI
      · intro x
        have := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt d * x i)
        have h2 : (Real.sqrt d * x i) ^ 2 = (d : ℝ) * (x i) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        simp only
        rw [h2] at this
        exact this
    have hval : ∫ x, (1 - (d : ℝ) * (x i) ^ 2 / 2) ∂μ = 1 - (d : ℝ) / 2 * ∫ x, (x i) ^ 2 ∂μ := by
      rw [integral_sub (integrable_const _) (((hint i).const_mul (d : ℝ)).div_const 2)]
      simp only [integral_const, probReal_univ, one_smul]
      rw [integral_div, integral_const_mul]
      ring
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hfin : (d : ℝ) / 2 * ∫ x, (x i) ^ 2 ∂μ ≤ 1 / 2 := by
      calc (d : ℝ) / 2 * ∫ x, (x i) ^ 2 ∂μ ≤ (d : ℝ) / 2 * (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hi (by positivity)
        _ = 1 / 2 := by field_simp
    calc (1 : ℝ) / 2 ≤ (charFun μ (Real.sqrt d • EuclideanSpace.single i (1 : ℝ))).re := by
          rw [hre]; linarith
      _ ≤ ‖charFun μ (Real.sqrt d • EuclideanSpace.single i (1 : ℝ))‖ := Complex.re_le_norm _

theorem sqrtTop : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem ev1 (C : ℝ) : ∀ᶠ d : ℕ in atTop, C * Real.exp (-(Real.sqrt (d : ℝ) ^ (99 / 100 : ℝ))) < 1 / 2 := by
  have h : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ) ^ (99 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp sqrtTop
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul C
  rw [mul_zero] at h2
  exact h2.eventually (gt_mem_nhds (by norm_num))

theorem ev2 (K : ℝ) (hK : 0 < K) : ∀ᶠ d : ℕ in atTop, K * Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) := by
  have h : Tendsto (fun d : ℕ => (d : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (4 * K), eventually_ge_atTop 1] with d hd1 hd2
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd2
  have hl := Real.log_le_rpow_div hdpos.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hsq : Real.sqrt (d : ℝ) = (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hdpos]; norm_num
  have hp : (0 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by positivity
  calc K * Real.log (d : ℝ) ≤ K * ((d : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) :=
        mul_le_mul_of_nonneg_left hl hK.le
    _ = (4 * K) * (d : ℝ) ^ (1 / 4 : ℝ) := by ring
    _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hd1 hp
    _ = Real.sqrt (d : ℝ) := hsq.symm

theorem ev3 (C : ℝ) : ∀ᶠ d : ℕ in atTop, C / Real.sqrt (d : ℝ) ^ 1 < 1 / 2 := by
  have h2 : Tendsto (fun d : ℕ => C / Real.sqrt (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop sqrtTop
  have := h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  simpa using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356870.main) := by
  intro h
  rcases h with ⟨D, μ, C, hC, hu, hd⟩ | ⟨D, μ, C, K, hC, hK, hu, hd⟩ | ⟨D, μ, R, hu, hRpos, hR, hk⟩
  · obtain ⟨d, ⟨hdD, hd1⟩, hev⟩ := ((eventually_ge_atTop D).and (eventually_ge_atTop 1)).and (ev1 C) |>.exists
    obtain ⟨ω, hω, hlow⟩ := lowerL d hd1 (μ d) (hu d hdD).1 (hu d hdD).2
    have := hd d hdD ω (by rw [hω]; positivity)
    simp only [StretchedExponential, hω] at this
    linarith
  · obtain ⟨d, ⟨⟨hdD, hd1⟩, hev⟩, hev2⟩ := (((eventually_ge_atTop D).and (eventually_ge_atTop 1)).and (ev1 C)).and (ev2 K hK) |>.exists
    obtain ⟨ω, hω, hlow⟩ := lowerL d hd1 (μ d) (hu d hdD).1 (hu d hdD).2
    have := hd d hdD ω (by rw [hω]; exact hev2)
    simp only [StretchedExponential, hω] at this
    linarith
  · obtain ⟨Cc, hCc, hdb⟩ := hk 1 one_pos
    obtain ⟨d, ⟨⟨hdD, hd1⟩, hRd⟩, hev⟩ := (((eventually_ge_atTop D).and (eventually_ge_atTop 1)).and (hR (1 / 4) (by norm_num))).and (ev3 Cc) |>.exists
    obtain ⟨ω, hω, hlow⟩ := lowerL d hd1 (μ d) (hu d hdD).1 (hu d hdD).2
    have hdpos : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hle : R d ≤ ‖ω‖ := by
      rw [hω, Real.sqrt_eq_rpow]
      exact hRd.trans (Real.rpow_le_rpow_of_exponent_le hdpos (by norm_num))
    have := hdb d hdD ω hle
    rw [hω] at this
    linarith
