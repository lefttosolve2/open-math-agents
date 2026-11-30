import OMAStatements.S_mo_67011

open OMA.S_mo_67011 MeasureTheory Set Filter Topology
open scoped Interval

namespace ExponentialIntegralSeries

noncomputable def seriesDerivTerm (n : ℕ) (z : ℂ) : ℂ :=
  -((-z) ^ n) / ((n + 1).factorial : ℂ)

lemma term_hasDeriv (n : ℕ) (z : ℂ) :
    HasDerivAt (seriesTerm n) (seriesDerivTerm n z) z := by
  have h := ((hasDerivAt_id z).neg.pow (n + 1)).div_const
    (((n + 1 : ℕ) : ℂ) * ((n + 1).factorial : ℂ))
  apply h.congr_deriv
  simp only [seriesDerivTerm, Pi.neg_apply, id_eq, Nat.add_sub_cancel]
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp [hne]

lemma derivative_bound {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖seriesDerivTerm n z‖ ≤ R ^ n / (n.factorial : ℝ) := by
  rw [seriesDerivTerm, norm_div, norm_neg, norm_pow, norm_neg, Complex.norm_natCast]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

lemma series_hasDeriv (z : ℂ) :
    HasDerivAt series (∑' n : ℕ, seriesDerivTerm n z) z := by
  let R := ‖z‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  apply hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0)
    (Real.summable_pow_div_factorial R) Metric.isOpen_ball (convex_ball _ _).isPreconnected
  · exact fun n y _ ↦ term_hasDeriv n y
  · intro n y hy
    apply derivative_bound hR.le
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < R).le
  · simpa [Metric.mem_ball] using hR
  · simp [seriesTerm]
  · simp only [Metric.mem_ball, dist_zero_right, R]
    linarith

lemma series_hasDeriv_ne_zero {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt series ((Complex.exp (-z) - 1) / z) z := by
  have hs : Summable (fun n ↦ seriesDerivTerm n z) :=
    .of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun n ↦
      derivative_bound (norm_nonneg _) n z le_rfl
  have hExp := NormedSpace.expSeries_div_hasSum_exp (-z)
  have hShift := hExp.summable.tsum_eq_zero_add
  have he : (∑' n : ℕ, seriesDerivTerm n z) * z = Complex.exp (-z) - 1 := by
    rw [← hs.tsum_mul_right]
    have hterm (n : ℕ) :
        seriesDerivTerm n z * z = (-z) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      rw [seriesDerivTerm, pow_succ]
      ring
    simp_rw [hterm]
    rw [hExp.tsum_eq] at hShift
    have ht : Complex.exp (-z) = 1 + ∑' n : ℕ, (-z) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      simpa [Complex.exp_eq_exp_ℂ] using hShift
    rw [ht]
    ring
  exact (series_hasDeriv z).congr_deriv ((eq_div_iff hz).mpr he)

lemma series_zero : series 0 = 0 := by
  simp [series, seriesTerm]

lemma real_series_hasDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (series y).re) ((Real.exp (-x) - 1) / x) x := by
  have h := (series_hasDeriv_ne_zero (show (x : ℂ) ≠ 0 by exact_mod_cast hx)).comp_ofReal
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  apply h'.congr_deriv
  change ((Complex.exp (-x) - 1) / (x : ℂ)).re = (Real.exp (-x) - 1) / x
  exact_mod_cast (Complex.ofReal_re ((Real.exp (-x) - 1) / x))

lemma exp_neg_hasDeriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  exact h.congr_deriv (by simp)

lemma integral_log_exp_near_zero :
    (∫ t in Ioc (0 : ℝ) 1, Real.log t * Real.exp (-t)) = (series 1).re := by
  let F (x : ℝ) := (1 - Real.exp (-x)) * Real.log x + (series x).re
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F (Real.log x * Real.exp (-x)) x := by
    have he := exp_neg_hasDeriv x
    have hb := (((hasDerivAt_const x (1 : ℝ)).sub he).mul (Real.hasDerivAt_log hx.ne')).add
      (real_series_hasDeriv hx.ne')
    apply hb.congr_deriv
    simp only [Pi.sub_apply]
    field_simp [hx.ne']
    ring
  have hI : IntervalIntegrable (fun t : ℝ ↦ Real.log t * Real.exp (-t)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn (by fun_prop)
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hy : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (exp_neg_hasDeriv 0)).congr_deriv (by simp)
    have hy' : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_eq_inv_mul] using hy.tendsto_slope_zero_right
    have hlog : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
        Real.continuous_mul_log.continuousAt
      simpa only [zero_mul] using h.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have hh := hy'.mul hlog
      rw [mul_zero] at hh
      apply hh.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≠ 0 := (show 0 < x from hx).ne'
      field_simp
    have hseries : Tendsto (fun x : ℝ ↦ (series x).re) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ (series x).re) :=
        Complex.continuous_re.comp ((continuous_iff_continuousAt.mpr
          (fun z ↦ (series_hasDeriv z).continuousAt)).comp Complex.continuous_ofReal)
      have ht : Tendsto (fun x : ℝ ↦ (series x).re) (𝓝 0) (𝓝 (series (↑(0 : ℝ) : ℂ)).re) :=
        hc.continuousAt
      simp only [Complex.ofReal_zero, series_zero, Complex.zero_re] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    simpa [F] using hprod.add hseries
  have hF1 : Tendsto F (𝓝[<] 1) (𝓝 (series 1).re) := by
    have ht : Tendsto F (𝓝 1) (𝓝 (F 1)) := (hd 1 one_pos).continuousAt
    have h1 : F 1 = (series 1).re := by simp [F]
    rw [h1] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun t ht ↦ hd t ht.1) hI hF0 hF1
  simpa [intervalIntegral.integral_of_le zero_le_one] using hFTC

lemma log_exp_tail_integrable :
    IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi 1) := by
  have h₁ : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Ioi 1) := by
    have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    apply IntegrableOn.mono_set _ (Ioi_subset_Ioi zero_le_one)
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm] using h
  refine h₁.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ ?_))
  intro t ht
  have ht' : (1 : ℝ) < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.log_nonneg ht'.le) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (Real.log_le_self (zero_lt_one.trans ht').le) (Real.exp_pos _).le

lemma exp_div_tail_integrable :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t) (Ioi 1) := by
  have hmeas : Measurable (fun t : ℝ ↦ Real.exp (-t) / t) :=
    (Real.continuous_exp.comp continuous_neg).measurable.div measurable_id
  refine (integrableOn_exp_neg_Ioi 1).mono' hmeas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ ?_))
  intro t ht
  have ht' : (1 : ℝ) < t := ht
  have ht0 := zero_lt_one.trans ht'
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht0.le)]
  exact div_le_self (Real.exp_pos _).le ht'.le

lemma integral_log_exp_tail :
    (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t)) =
      ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t := by
  let F (x : ℝ) := -Real.exp (-x) * Real.log x
  have hd (x : ℝ) (hx : x ∈ Ici (1 : ℝ)) :
      HasDerivAt F (Real.log x * Real.exp (-x) - Real.exp (-x) / x) x := by
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have he := exp_neg_hasDeriv x
    apply (he.neg.mul (Real.hasDerivAt_log hx'.ne')).congr_deriv
    simp only [Pi.neg_apply]
    field_simp [hx'.ne']
    ring
  have h0 : Tendsto F atTop (𝓝 0) := by
    have hUpper : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one, neg_one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos
    apply squeeze_zero_norm' _ hUpper
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    dsimp only [F]
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.log_nonneg ht), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (zero_le_one.trans ht)) (Real.exp_pos _).le
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (log_exp_tail_integrable.sub exp_div_tail_integrable) h0
  rw [integral_sub log_exp_tail_integrable exp_div_tail_integrable] at hFTC
  simpa [F, sub_eq_zero] using hFTC

lemma gamma_derivative_integral :
    (∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t)) = -Real.eulerMascheroniConstant := by
  have hg : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    have hn : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hn] with z hz
    exact Complex.Gamma_eq_integral hz
  have h := Complex.hasDerivAt_Gamma_one.congr_of_eventuallyEq hg.symm
  have he := h.unique (Complex.hasDerivAt_GammaIntegral (s := 1) (by simp))
  simp only [sub_self, Complex.cpow_zero, one_mul, ← Complex.ofReal_mul, integral_complex_ofReal] at he
  exact_mod_cast he.symm

lemma constant_identity :
    (∫ t in Ioi (1 : ℝ), Real.exp (-t) / t) =
      -Real.eulerMascheroniConstant - (series 1).re := by
  have hi : IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_log'.mul_continuousOn (by fun_prop)).1
  have hdis : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := disjoint_left.mpr (fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂)
  have h := gamma_derivative_integral
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union₀ hdis.aedisjoint measurableSet_Ioi.nullMeasurableSet hi log_exp_tail_integrable,
    integral_log_exp_near_zero, integral_log_exp_tail] at h
  linarith

lemma series_one_real : ((series 1).re : ℂ) = series 1 := by
  let c (n : ℕ) : ℝ := (-1) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
  have h (n : ℕ) : seriesTerm n 1 = (c n : ℂ) := by
    simp [seriesTerm, c]
  have hser : series 1 = Complex.ofReal (∑' n, c n) :=
    (tsum_congr h).trans (Complex.ofReal_tsum c).symm
  rw [hser, Complex.ofReal_re]

lemma segment_slit {z : ℂ} (hz : z ∈ Complex.slitPlane) {s : ℝ} (hs : s ∈ Icc 0 1) :
    segmentPoint z s ∈ Complex.slitPlane := by
  have h : (1 : ℂ) + (z - 1) = z := by ring
  have hmem : (1 : ℂ) + (z - 1) ∈ Complex.slitPlane := h.symm ▸ hz
  simpa [segmentPoint, Algebra.smul_def] using
    Complex.starConvex_one_slitPlane.add_smul_mem hmem hs.1 hs.2

lemma path_integral {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (∫ s in (0 : ℝ)..1, (Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1)) =
      Complex.log z + series z - series 1 := by
  have hfun (s : ℝ) : HasDerivAt (segmentPoint z) (z - 1) s := by
    exact (((hasDerivAt_id (s : ℂ)).comp_ofReal.mul_const (z - 1)).const_add 1).congr_deriv (by simp)
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s ↦ Complex.log (segmentPoint z s) + series (segmentPoint z s))
      ((Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1)) s := by
    intro s hs
    have hmem := segment_slit hz (by simpa [uIcc_of_le zero_le_one] using hs)
    have hn := Complex.slitPlane_ne_zero hmem
    have h := ((Complex.hasDerivAt_log hmem).add (series_hasDeriv_ne_zero hn)).scomp s (hfun s)
    apply h.congr_deriv
    rw [smul_eq_mul]
    field_simp [hn]
    ring
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (Complex.exp (-(segmentPoint z s)) / segmentPoint z s) * (z - 1)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hc : Continuous (segmentPoint z) := by unfold segmentPoint; fun_prop
    exact ((hc.neg.cexp.continuousOn.div hc.continuousOn (fun s hs ↦
      Complex.slitPlane_ne_zero (segment_slit hz (by simpa [uIcc_of_le zero_le_one] using hs)))).mul
      continuousOn_const)
  simpa [segmentPoint] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

end ExponentialIntegralSeries

open ExponentialIntegralSeries

theorem OMA.solution : type_of% @OMA.S_mo_67011.main := by
  intro z hz
  have h := congrArg Complex.ofReal constant_identity
  push_cast at h
  rw [series_one_real] at h
  rw [exponentialIntegral, path_integral hz, h]
  ring
