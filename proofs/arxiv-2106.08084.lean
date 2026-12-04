import OMAStatements.S_arxiv_2106_08084

open Filter MeasureTheory Metric Set OMA.S_arxiv_2106_08084

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  have hcube_meas : MeasurableSet (cube d) := by
    have heq : cube d = ⋂ i : Fin (d + 1), (fun x : Space d => x i) ⁻¹' Icc (0 : ℝ) 1 := by
      ext x
      simp [cube]
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
  let g : Space d → ℝ := (cube d).indicator f
  have hg_int : Integrable g volume := hf.integrable_indicator hcube_meas
  have hae_leb :=
    IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure (Space d)))
      hg_int.locallyIntegrable 1
  have hae_rest := ae_restrict_of_ae (s := cube d) hae_leb
  filter_upwards [hae_rest, ae_restrict_mem hcube_meas] with x hx hx_mem
  have hgx : g x = f x := indicator_of_mem hx_mem f
  have hleb : LebesguePointOnCube f x := by
    unfold LebesguePointOnCube
    have h1 := hx (fun _ : ℝ => x) (fun r : ℝ => r) tendsto_id
      (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => by
        simp only [mem_closedBall, dist_self]
        have hr0 : 0 < r := hr
        linarith)
    exact h1
  refine ⟨hleb, fun E hE hshrink => ?_⟩
  rcases hshrink with ⟨a, r, ha_pos, hr_lim, hball⟩
  have hr_within : Tendsto r atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
      (Filter.Eventually.of_forall fun n => (hball n).1)
  have hball_tend : Tendsto (fun n => ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume)
      atTop (nhds 0) := hleb.comp hr_within
  have hbound_tend : Tendsto (fun n => a⁻¹ * ⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume)
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a⁻¹)).mul hball_tend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbound_tend
  rcases hE n with ⟨hEn_meas, hEn_sub⟩
  rcases hball n with ⟨hrn_pos, hEn_ball, hvol_ge⟩
  have hvol_ball_eq : volume (closedBall x (r n)) = volume (ball x (r n)) :=
    Measure.addHaar_closedBall_eq_addHaar_ball volume x (r n)
  have hvol_ball_pos : 0 < volume (ball x (r n)) := measure_ball_pos volume x hrn_pos
  have hvol_ball_lt : volume (ball x (r n)) < ⊤ := measure_ball_lt_top
  have hvol_cball_pos : 0 < volume.real (closedBall x (r n)) := by
    rw [Measure.real, hvol_ball_eq]
    exact ENNReal.toReal_pos hvol_ball_pos.ne' hvol_ball_lt.ne
  have hvol_En_le : volume (E n) ≤ volume (ball x (r n)) := measure_mono hEn_ball
  have hvol_En_lt : volume (E n) < ⊤ := lt_of_le_of_lt hvol_En_le hvol_ball_lt
  have hvol_En_real_ge : a * volume.real (closedBall x (r n)) ≤ volume.real (E n) := by
    rwa [Measure.real, hvol_ball_eq, ← Measure.real]
  have hvol_En_real_pos : 0 < volume.real (E n) := by
    have : 0 < a * volume.real (closedBall x (r n)) := mul_pos ha_pos hvol_cball_pos
    linarith
  have hvol_En_ne0 : volume (E n) ≠ 0 := by
    intro h0
    rw [Measure.real, h0, ENNReal.toReal_zero] at hvol_En_real_pos
    linarith
  have hf_En_int : IntegrableOn f (E n) volume := hf.mono_set hEn_sub
  have havg_sub : (⨍ y in E n, f y ∂volume) - f x = ⨍ y in E n, (f y - f x) ∂volume := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    have hconst : IntegrableOn (fun _ : Space d => f x) (E n) volume :=
      integrableOn_const hvol_En_lt.ne
    rw [integral_sub hf_En_int hconst, setIntegral_const, smul_eq_mul]
    field_simp [hvol_En_real_pos.ne']
  rw [havg_sub, setAverage_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr hvol_En_real_pos)]
  have hnorm_int : |∫ y in E n, (f y - f x) ∂volume| ≤ ∫ y in E n, ‖f y - f x‖ ∂volume := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => f y - f x)
  have hEq_g : ∫ y in E n, ‖f y - f x‖ ∂volume = ∫ y in E n, ‖g y - g x‖ ∂volume := by
    refine setIntegral_congr_fun hEn_meas fun y hy => ?_
    rw [hgx]
    dsimp only [g]
    rw [indicator_of_mem (hEn_sub hy)]
  have hmono_int : ∫ y in E n, ‖g y - g x‖ ∂volume ≤
      ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
    have hg_sub_int : IntegrableOn (fun y => ‖g y - g x‖) (closedBall x (r n)) volume :=
      (hg_int.integrableOn.sub (integrableOn_const (by rw [hvol_ball_eq]; exact hvol_ball_lt.ne))).norm
    exact setIntegral_mono_set hg_sub_int (Filter.Eventually.of_forall fun y => norm_nonneg _)
      (HasSubset.Subset.eventuallyLE (hEn_ball.trans ball_subset_closedBall))
  have hint_nonneg : 0 ≤ ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume :=
    integral_nonneg fun _ => norm_nonneg _
  have hinv_le : (volume.real (E n))⁻¹ ≤ (a * volume.real (closedBall x (r n)))⁻¹ :=
    inv_anti₀ (mul_pos ha_pos hvol_cball_pos) hvol_En_real_ge
  rw [setAverage_eq, smul_eq_mul]
  calc (volume.real (E n))⁻¹ * |∫ y in E n, (f y - f x) ∂volume|
      ≤ (volume.real (E n))⁻¹ * ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume := by
        refine mul_le_mul_of_nonneg_left (hnorm_int.trans (hEq_g ▸ hmono_int))
          (inv_nonneg.mpr hvol_En_real_pos.le)
    _ ≤ (a * volume.real (closedBall x (r n)))⁻¹ *
          ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume :=
        mul_le_mul_of_nonneg_right hinv_le hint_nonneg
    _ = a⁻¹ * ((volume.real (closedBall x (r n)))⁻¹ *
          ∫ y in closedBall x (r n), ‖g y - g x‖ ∂volume) := by
        rw [mul_inv, mul_assoc]
