import OMAStatements.S_arxiv_2010_02981

open MeasureTheory OMA.S_arxiv_2010_02981

private lemma pi_rpow_half_pow (d : ℕ) :
    Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 1
  ring

private lemma volume_real_ball_euclidean {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      r ^ d * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold Measure.real
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, pi_rpow_half_pow]
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hC : 0 ≤ Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr d) hC)]

private lemma beta_real_integral {γ : ℝ} (hγ : 0 < γ) {β : ℝ} (hβ : 0 < β) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (γ - 1) * (1 - u) ^ (β - 1) =
      Real.Gamma γ * Real.Gamma β / Real.Gamma (γ + β) := by
  have hre1 : (0 : ℝ) < (γ : ℂ).re := by simpa using hγ
  have hre2 : (0 : ℝ) < (β : ℂ).re := by simpa using hβ
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (γ : ℂ) (β : ℂ) hre1 hre2
  unfold Complex.betaIntegral at hbeta
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hbeta
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, ((u : ℂ) ^ ((γ : ℂ) - 1) * (1 - (u : ℂ)) ^ ((β : ℂ) - 1)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, ((u ^ (γ - 1) * (1 - u) ^ (β - 1) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    rw [show (γ : ℂ) - 1 = ((γ - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hu0, ← Complex.ofReal_cpow hu1, ← Complex.ofReal_mul]
  have hof : ∫ u in Set.Ioo (0 : ℝ) 1, ((u ^ (γ - 1) * (1 - u) ^ (β - 1) : ℝ) : ℂ) =
      ((∫ u in Set.Ioo (0 : ℝ) 1, u ^ (γ - 1) * (1 - u) ^ (β - 1) : ℝ) : ℂ) :=
    integral_ofReal (f := fun u : ℝ => u ^ (γ - 1) * (1 - u) ^ (β - 1))
  rw [hcongr, hof] at hbeta
  have hgam_eq : Complex.Gamma (γ : ℂ) * Complex.Gamma (β : ℂ) / Complex.Gamma ((γ : ℂ) + (β : ℂ)) =
      ((Real.Gamma γ * Real.Gamma β / Real.Gamma (γ + β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [hgam_eq] at hbeta
  exact Complex.ofReal_injective hbeta

private lemma pow_two_mul_pi_cancel {d : ℕ} {a b : ℝ} (hb : b ≠ 0) :
    ((2 * Real.pi) ^ d)⁻¹ * (Real.pi ^ ((d : ℝ) / 2) * (a / b)) =
      a / (2 ^ d * Real.pi ^ ((d : ℝ) / 2) * b) := by
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hpi_sq : Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_natCast]
    congr 1
    ring
  rw [mul_pow, hpi_sq]
  field_simp [hpi_ne, h2_ne, hb]

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  have hgam_d_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hgam_tot_pos : 0 < Real.Gamma (γ + (d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have hfn : (fun p : EuclideanSpace ℝ (Fin d) => negativeMoment 0 (‖p‖ ^ 2)) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator 1 := by
      ext p
      unfold negativeMoment
      by_cases h : ‖p‖ ^ 2 < 1
      · have hmem : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [Metric.mem_ball, dist_zero_right]
          nlinarith [norm_nonneg p]
        rw [if_pos h, Set.indicator_of_mem hmem, Real.rpow_zero]
        rfl
      · have hnot : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [Metric.mem_ball, dist_zero_right]
          intro hlt
          exact h (by nlinarith [norm_nonneg p])
        rw [if_neg h, Set.indicator_of_notMem hnot]
    rw [hfn, integral_indicator_one measurableSet_ball, volume_real_ball_euclidean hd zero_le_one,
      one_pow, one_mul, zero_add, zero_add, Real.Gamma_one]
    have hmul : Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) =
        Real.pi ^ ((d : ℝ) / 2) * (1 / Real.Gamma ((d : ℝ) / 2 + 1)) := by ring
    rw [hmul]
    exact pow_two_mul_pi_cancel hgam_d_pos.ne'
  · have hnn : ∀ p : EuclideanSpace ℝ (Fin d), 0 ≤ negativeMoment γ (‖p‖ ^ 2) := by
      intro p
      unfold negativeMoment
      split_ifs with h
      · exact Real.rpow_nonneg (by linarith) γ
      · exact le_rfl
    have hle1 : ∀ p : EuclideanSpace ℝ (Fin d),
        negativeMoment γ (‖p‖ ^ 2) ≤
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ => (1 : ℝ)) p := by
      intro p
      unfold negativeMoment
      by_cases h : ‖p‖ ^ 2 < 1
      · have hmem : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [Metric.mem_ball, dist_zero_right]
          nlinarith [norm_nonneg p]
        rw [if_pos h, Set.indicator_of_mem hmem]
        exact Real.rpow_le_one (by linarith) (by nlinarith [norm_nonneg p]) hγ_pos.le
      · have hnot : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [Metric.mem_ball, dist_zero_right]
          intro hlt
          exact h (by nlinarith [norm_nonneg p])
        rw [if_neg h, Set.indicator_of_notMem hnot]
    have hint_ball : Integrable
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) => negativeMoment γ (‖p‖ ^ 2)) volume := by
      have heq : (fun p : EuclideanSpace ℝ (Fin d) => negativeMoment γ (‖p‖ ^ 2)) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun p => (1 - ‖p‖ ^ 2) ^ γ) := by
        ext p
        unfold negativeMoment
        by_cases h : ‖p‖ ^ 2 < 1
        · have hmem : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            rw [Metric.mem_ball, dist_zero_right]
            nlinarith [norm_nonneg p]
          rw [if_pos h, Set.indicator_of_mem hmem]
        · have hnot : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            rw [Metric.mem_ball, dist_zero_right]
            intro hlt
            exact h (by nlinarith [norm_nonneg p])
          rw [if_neg h, Set.indicator_of_notMem hnot]
      rw [heq]
      have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) => (1 - ‖p‖ ^ 2) ^ γ) :=
        ((continuous_const.sub (continuous_norm.pow 2)).rpow_const fun _ => Or.inr hγ_pos.le)
      exact (hcont.measurable.indicator measurableSet_ball).aestronglyMeasurable
    have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) => negativeMoment γ (‖p‖ ^ 2)) volume :=
      hint_ball.mono' hmeas (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn p)]
        exact hle1 p)
    have hlayer := hint.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hnn)
    set C : ℝ := Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)
    have hmeas_t : ∀ t : ℝ, 0 < t →
        volume.real {p : EuclideanSpace ℝ (Fin d) | t < negativeMoment γ (‖p‖ ^ 2)} =
          C * (if t < 1 then (1 - t ^ (1 / γ)) ^ ((d : ℝ) / 2) else 0) := by
      intro t ht
      by_cases ht1 : t < 1
      · rw [if_pos ht1]
        have htpow_lt : t ^ (1 / γ) < 1 := Real.rpow_lt_one ht.le ht1 (by positivity)
        have htpow_pos : 0 < t ^ (1 / γ) := Real.rpow_pos_of_pos ht _
        have hset : {p : EuclideanSpace ℝ (Fin d) | t < negativeMoment γ (‖p‖ ^ 2)} =
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (1 - t ^ (1 / γ))) := by
          ext p
          simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
          unfold negativeMoment
          constructor
          · intro hlt
            have hp1 : ‖p‖ ^ 2 < 1 := by
              by_contra hnot
              rw [if_neg hnot] at hlt
              linarith
            rw [if_pos hp1] at hlt
            have h1 : t ^ (1 / γ) < ((1 - ‖p‖ ^ 2) ^ γ) ^ (1 / γ) :=
              Real.rpow_lt_rpow ht.le hlt (by positivity)
            rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hγ_pos.ne', Real.rpow_one] at h1
            exact (Real.lt_sqrt (norm_nonneg p)).mpr (by linarith)
          · intro hlt
            have hsq : ‖p‖ ^ 2 < 1 - t ^ (1 / γ) := (Real.lt_sqrt (norm_nonneg p)).mp hlt
            have hp1 : ‖p‖ ^ 2 < 1 := by linarith
            rw [if_pos hp1]
            have h1 : (t ^ (1 / γ)) ^ γ < (1 - ‖p‖ ^ 2) ^ γ :=
              Real.rpow_lt_rpow htpow_pos.le (by linarith) hγ_pos
            rwa [← Real.rpow_mul ht.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at h1
        rw [hset, volume_real_ball_euclidean hd (Real.sqrt_nonneg _)]
        have hsqrt_pow : Real.sqrt (1 - t ^ (1 / γ)) ^ d = (1 - t ^ (1 / γ)) ^ ((d : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1; ring
        rw [hsqrt_pow, mul_comm]
      · rw [if_neg ht1, mul_zero]
        have hempty : {p : EuclideanSpace ℝ (Fin d) | t < negativeMoment γ (‖p‖ ^ 2)} = ∅ := by
          ext p
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          have h1 : negativeMoment γ (‖p‖ ^ 2) ≤ 1 := by
            have := hle1 p
            by_cases hm : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
            · rwa [Set.indicator_of_mem hm] at this
            · rw [Set.indicator_of_notMem hm] at this; linarith
          linarith
        rw [hempty, measureReal_empty]
    have hlayer2 : ∫ p : EuclideanSpace ℝ (Fin d), negativeMoment γ (‖p‖ ^ 2) =
        C * ∫ t in Set.Ioi (0 : ℝ), if t < 1 then (1 - t ^ (1 / γ)) ^ ((d : ℝ) / 2) else 0 := by
      rw [hlayer, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => hmeas_t t ht
    have hsubst : ∫ t in Set.Ioi (0 : ℝ), (if t < 1 then (1 - t ^ (1 / γ)) ^ ((d : ℝ) / 2) else 0) =
        γ * ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (γ - 1) * (1 - u) ^ (((d : ℝ) / 2 + 1) - 1) := by
      rw [← integral_comp_rpow_Ioi_of_pos (g := fun t : ℝ =>
        if t < 1 then (1 - t ^ (1 / γ)) ^ ((d : ℝ) / 2) else 0) hγ_pos]
      have hcongr : ∫ u in Set.Ioi (0 : ℝ),
          (γ * u ^ (γ - 1)) • (if u ^ γ < 1 then (1 - (u ^ γ) ^ (1 / γ)) ^ ((d : ℝ) / 2) else 0) =
          ∫ u in Set.Ioi (0 : ℝ),
            (Set.Iio (1 : ℝ)).indicator
              (fun u => γ * (u ^ (γ - 1) * (1 - u) ^ (((d : ℝ) / 2 + 1) - 1))) u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 < u := hu
        rw [smul_eq_mul]
        by_cases hu1 : u < 1
        · have hpow1 : u ^ γ < 1 := Real.rpow_lt_one hu0.le hu1 hγ_pos
          rw [if_pos hpow1, Set.indicator_of_mem (Set.mem_Iio.mpr hu1), ← Real.rpow_mul hu0.le,
            mul_one_div_cancel hγ_pos.ne', Real.rpow_one, add_sub_cancel_right, mul_assoc]
        · have hpow1 : ¬ (u ^ γ < 1) := by
            push_neg at hu1 ⊢
            exact Real.one_le_rpow hu1 hγ_pos.le
          rw [if_neg hpow1, Set.indicator_of_notMem (by simpa [Set.mem_Iio] using hu1), mul_zero]
      rw [hcongr, setIntegral_indicator measurableSet_Iio]
      have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio (1 : ℝ) = Set.Ioo 0 1 := rfl
      rw [hinter, integral_const_mul]
    rw [hlayer2, hsubst, beta_real_integral hγ_pos (by positivity)]
    have hmul_eq : C * (γ * (Real.Gamma γ * Real.Gamma ((d : ℝ) / 2 + 1) /
        Real.Gamma (γ + ((d : ℝ) / 2 + 1)))) =
        Real.pi ^ ((d : ℝ) / 2) * (Real.Gamma (γ + 1) / Real.Gamma (γ + (d : ℝ) / 2 + 1)) := by
      dsimp only [C]
      rw [Real.Gamma_add_one hγ_pos.ne', ← add_assoc]
      field_simp [hgam_d_pos.ne', hgam_tot_pos.ne']
    rw [hmul_eq]
    exact pow_two_mul_pi_cancel hgam_tot_pos.ne'
