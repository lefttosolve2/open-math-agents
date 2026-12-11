import OMAStatements.S_mo_242039

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_242039

private noncomputable def taper (x : ℝ) : ℝ := max 0 (min 1 (2 - 2 * |x|))
private noncomputable def wave (x : ℝ) : ℝ :=
  2 + Real.sin (Real.log |x|) + Real.cos (Real.log |x|)
private noncomputable def weight (x : ℝ) : ℝ :=
  if x = 0 then 0 else taper x * wave x
private noncomputable def tent (y : ℝ) : ℝ := max 0 (1 - |y|)

-- The vertical support moves to infinity as the horizontal coordinate approaches zero.
private noncomputable def density (z : ℝ × ℝ) : ℝ :=
  weight z.1 * tent (z.2 - |z.1|⁻¹)

private lemma wave_bounds (x : ℝ) : 0 ≤ wave x ∧ wave x ≤ 4 := by
  unfold wave
  constructor <;> linarith [Real.neg_one_le_sin (Real.log |x|),
    Real.neg_one_le_cos (Real.log |x|), Real.sin_le_one (Real.log |x|),
    Real.cos_le_one (Real.log |x|)]

private lemma weight_bounds (x : ℝ) : 0 ≤ weight x ∧ weight x ≤ 4 := by
  unfold weight
  split_ifs
  · norm_num
  · have ht : 0 ≤ taper x ∧ taper x ≤ 1 := by
      unfold taper
      exact ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    exact ⟨mul_nonneg ht.1 (wave_bounds x).1,
      (mul_le_mul_of_nonneg_right ht.2 (wave_bounds x).1).trans (by simpa using (wave_bounds x).2)⟩

private lemma weight_zero {x : ℝ} (hx : 1 ≤ |x|) : weight x = 0 := by
  have h : 2 - 2 * |x| ≤ 0 := by linarith
  simp [weight, taper, max_eq_left ((min_le_right 1 _).trans h)]

private lemma weight_small {x : ℝ} (hx : x ≠ 0) (hs : |x| ≤ 1 / 2) :
    weight x = wave x := by
  have h : 1 ≤ 2 - 2 * |x| := by linarith
  simp [weight, taper, hx, min_eq_left h]

private lemma weight_measurable : Measurable weight := by
  unfold weight taper wave
  apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
  fun_prop

private lemma tent_continuous : Continuous tent := by
  unfold tent
  fun_prop

private lemma tent_zero {y : ℝ} (hy : 1 ≤ |y|) : tent y = 0 := by
  unfold tent
  exact max_eq_left (by linarith)

private lemma density_nonneg (z : ℝ × ℝ) : 0 ≤ density z :=
  mul_nonneg (weight_bounds z.1).1 (le_max_left ..)

private lemma density_continuous : Continuous density := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.1 = 0
  · have hy : ∀ᶠ w : ℝ × ℝ in 𝓝 z, w.2 < |z.2| + 1 :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const
        (by linarith [le_abs_self z.2])
    have hc : 0 < |z.2| + 2 := by positivity
    have hx : ∀ᶠ w : ℝ × ℝ in 𝓝 z, |w.1| < (|z.2| + 2)⁻¹ :=
      (continuous_fst.abs.continuousAt).eventually_lt continuousAt_const
        (by simpa [hz] using inv_pos.mpr hc)
    have he : density =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hx, hy] with w hwx hwy
      by_cases hw : w.1 = 0
      · simp [density, weight, hw]
      · have hi : |z.2| + 2 < |w.1|⁻¹ := by
          have hh := inv_lt_inv₀ (inv_pos.mpr hc) (abs_pos.mpr hw) |>.mpr hwx
          simpa using hh
        have hab : 1 ≤ |w.2 - |w.1|⁻¹| := by
          have hn := neg_le_abs (w.2 - |w.1|⁻¹)
          linarith
        simp [density, tent_zero hab]
    rw [ContinuousAt, show density z = 0 by simp [density, weight, hz]]
    exact tendsto_const_nhds.congr' he.symm
  · have hx : ∀ᶠ w : ℝ × ℝ in 𝓝 z, w.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually_ne hz
    let g : ℝ × ℝ → ℝ := fun w ↦ taper w.1 * wave w.1 * tent (w.2 - |w.1|⁻¹)
    have hw : ContinuousAt (fun w : ℝ × ℝ ↦ Real.log |w.1|) z :=
      continuous_fst.abs.continuousAt.log (abs_ne_zero.mpr hz)
    have hi : ContinuousAt (fun w : ℝ × ℝ ↦ |w.1|⁻¹) z :=
      continuous_fst.abs.continuousAt.inv₀ (abs_ne_zero.mpr hz)
    have ht : ContinuousAt (fun w : ℝ × ℝ ↦ taper w.1) z := by
      unfold taper
      fun_prop
    have hg : ContinuousAt g z :=
      (ht.mul ((continuousAt_const.add (Real.continuous_sin.continuousAt.comp hw)).add
        (Real.continuous_cos.continuousAt.comp hw))).mul
        (tent_continuous.continuousAt.comp (continuous_snd.continuousAt.sub hi))
    have he : density =ᶠ[𝓝 z] g := hx.mono fun w h ↦ by simp [density, weight, g, h]
    rw [ContinuousAt, show density z = g z by simp [density, weight, g, hz]]
    exact hg.tendsto.congr' he.symm

private lemma lpBall_fst_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : ℝ × ℝ}
    (hb : b ∈ lpBall p) : b.1 ≤ 1 := by
  change dist (WithLp.toLp p b) 0 ≤ 1 at hb
  rw [dist_zero_right] at hb
  have hnorm : ‖(WithLp.toLp p b).fst‖ ≤ ‖WithLp.toLp p b‖ := by
    apply WithLp.norm_fst_le
  exact (le_abs_self b.1).trans (by
    simpa only [WithLp.toLp_fst, Real.norm_eq_abs] using hnorm.trans hb)

private lemma lpBall_axis (p : ℝ≥0∞) [Fact (1 ≤ p)] : (1, 0) ∈ lpBall p := by
  change dist (WithLp.toLp p (1, (0 : ℝ))) 0 ≤ 1
  rw [dist_zero_right, WithLp.norm_toLp_fst, norm_one]

private lemma enlarged_eq (B : Set (ℝ × ℝ)) (hbound : ∀ b ∈ B, b.1 ≤ 1)
    (haxis : (1, 0) ∈ B) {r : ℝ} (hr : 0 ≤ r) :
    enlarged B r = Prod.fst ⁻¹' Iic r := by
  ext1 z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change a.1 ≤ 0 at ha
    change a.1 + r * b.1 ≤ r
    linarith [mul_le_mul_of_nonneg_left (hbound b hb) hr]
  · intro hz
    change z.1 ≤ r at hz
    refine ⟨(z.1 - r, z.2), by change z.1 - r ≤ 0; linarith,
      (1, 0), haxis, ?_⟩
    apply Prod.ext
    · change z.1 = z.1 - r + r * 1
      ring
    · change z.2 = z.2 + r * 0
      ring

private noncomputable def tentMass : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (tent y)

private lemma tentMass_pos : 0 < tentMass := by
  have h : (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) ≤
      fun y ↦ ENNReal.ofReal (tent y) := by
    intro y
    by_cases hy : y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [indicator_of_mem hy]
      apply ENNReal.ofReal_le_ofReal
      exact (show 1 / 2 ≤ 1 - |y| by linarith [abs_le.mpr hy]).trans (le_max_right ..)
    · rw [indicator_of_notMem hy]
      exact zero_le
  have hle := lintegral_mono (μ := (volume : Measure ℝ)) h
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc] at hle
  have hp : 0 < ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2 - -(1 / 2) : ℝ) := by positivity
  exact hp.trans_le hle

private lemma tentMass_lt_top : tentMass < ∞ := by
  have h : (fun y ↦ ENNReal.ofReal (tent y)) ≤ (Icc (-1 : ℝ) 1).indicator (fun _ ↦ 1) := by
    intro y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hy, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (max_le zero_le_one (by linarith [abs_nonneg y]))
    · have ha : 1 ≤ |y| := le_of_lt (lt_of_not_ge fun h ↦ hy (abs_le.mp h))
      simp [indicator_of_notMem hy, tent_zero ha]
  have hle := lintegral_mono (μ := (volume : Measure ℝ)) h
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc] at hle
  exact hle.trans_lt (by simp)

private noncomputable def μ : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (density z))

private lemma mass (s : Set ℝ) (hs : MeasurableSet s) :
    μ (Prod.fst ⁻¹' s) = (∫⁻ x in s, ENNReal.ofReal (weight x)) * tentMass := by
  have he : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := prod_univ.symm
  rw [μ, withDensity_apply _ (measurable_fst hs), he]
  change ∫⁻ z, ENNReal.ofReal (density z) ∂(((volume : Measure ℝ).prod volume).restrict
    (s ×ˢ (univ : Set ℝ))) = _
  rw [← Measure.restrict_prod_eq_prod_univ, lintegral_prod _
    (density_continuous.measurable.ennreal_ofReal.aemeasurable)]
  have ht := tent_continuous.measurable.ennreal_ofReal
  refine (lintegral_congr fun x ↦ ?_).trans
    (lintegral_mul_const _ weight_measurable.ennreal_ofReal)
  simp only [density, ENNReal.ofReal_mul (weight_bounds x).1, sub_eq_add_neg]
  have hloc : Measurable (fun y : ℝ ↦ ENNReal.ofReal (tent (y + -|x|⁻¹))) :=
    ht.comp (measurable_id.add_const _)
  rw [lintegral_const_mul _ hloc,
    lintegral_add_right_eq_self (fun y ↦ ENNReal.ofReal (tent y))]
  rfl

private lemma weight_mass_lt_top : (∫⁻ x, ENNReal.ofReal (weight x)) < ∞ := by
  have h : (fun x ↦ ENNReal.ofReal (weight x)) ≤
      (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal 4) := by
    intro x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (weight_bounds x).2
    · have ha : 1 ≤ |x| := le_of_lt (lt_of_not_ge fun h ↦ hx (abs_le.mp h))
      simp [indicator_of_notMem hx, weight_zero ha]
  have hle := lintegral_mono (μ := (volume : Measure ℝ)) h
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc] at hle
  exact hle.trans_lt (by finiteness)

private lemma μ_finite : μ univ < ∞ := by
  rw [← preimage_univ (f := (Prod.fst : ℝ × ℝ → ℝ)), mass univ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.mul_lt_top weight_mass_lt_top tentMass_lt_top

private lemma μ_positive : 0 < μ halfPlane := by
  change 0 < μ (Prod.fst ⁻¹' Iic 0)
  rw [mass _ measurableSet_Iic]
  refine ENNReal.mul_pos ?_ tentMass_pos.ne'
  have h : (Icc (-(1 / 2 : ℝ)) (-(1 / 4))).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) ≤
      fun x ↦ ENNReal.ofReal (weight x) := by
    intro x
    by_cases hx : x ∈ Icc (-(1 / 2 : ℝ)) (-(1 / 4))
    · have hzero : x ≠ 0 := by linarith [hx.2]
      have habs : |x| ≤ 1 / 2 := by
        rw [abs_le]
        exact ⟨hx.1, by linarith [hx.2]⟩
      rw [indicator_of_mem hx]
      change ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (weight x)
      rw [weight_small hzero habs]
      apply ENNReal.ofReal_le_ofReal
      unfold wave
      nlinarith [Real.sin_sq_add_cos_sq (Real.log |x|),
        sq_nonneg (Real.sin (Real.log |x|) + 3 / 4),
        sq_nonneg (Real.cos (Real.log |x|) + 3 / 4)]
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hle := lintegral_mono (μ := (volume : Measure ℝ).restrict (Iic 0)) h
  have hsub : Icc (-(1 / 2 : ℝ)) (-(1 / 4)) ⊆ Iic 0 := fun _ hx ↦
    hx.2.trans (by norm_num)
  rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hsub, setLIntegral_const, Real.volume_Icc] at hle
  have hp : 0 < ENNReal.ofReal (1 / 2) * ENNReal.ofReal (-(1 / 4) - -(1 / 2) : ℝ) := by
    norm_num
  exact (hp.trans_le hle).ne'

private noncomputable def primitive (x : ℝ) : ℝ := x * (2 + Real.sin (Real.log x))

private lemma primitive_continuous : Continuous primitive := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, show primitive 0 = 0 by simp [primitive], Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < ε / 3 by positivity)] with y hy
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hy ⊢
    have hs : 0 ≤ 2 + Real.sin (Real.log y) := by linarith [Real.neg_one_le_sin (Real.log y)]
    rw [primitive, abs_mul, abs_of_nonneg hs]
    have hm : |y| * (2 + Real.sin (Real.log y)) ≤ |y| * 3 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sin_le_one (Real.log y)]) (abs_nonneg y)
    linarith
  · exact continuousAt_id.mul (continuousAt_const.add
      (Real.continuous_sin.continuousAt.comp (continuousAt_id.log hx)))

private lemma primitive_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt primitive (wave x) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have hs := (hasDerivAt_const x (2 : ℝ)).add hl.sin
  have hm := (hasDerivAt_id x).mul hs
  have hd : (1 : ℝ) * (2 + Real.sin (Real.log x)) +
      x * (0 + Real.cos (Real.log x) * x⁻¹) = wave x := by
    rw [wave, abs_of_pos hx]
    field_simp
    ring
  rw [← hd]
  exact hm

private lemma horizontal_mass {r : ℝ} (hr : 0 < r) (hs : r ≤ 1 / 2) :
    (∫⁻ x in Ioc 0 r, ENNReal.ofReal (weight x)).toReal = primitive r := by
  have hi : IntegrableOn weight (Ioc 0 r) := by
    have hc : IntegrableOn (fun _ : ℝ ↦ (4 : ℝ)) (Ioc 0 r) :=
      integrableOn_const (by simp [Real.volume_Ioc]) (by finiteness)
    apply hc.mono' weight_measurable.aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (weight_bounds x).1]
      exact (weight_bounds x).2
  have he : (∫⁻ x in Ioc 0 r, ENNReal.ofReal (weight x)).toReal = ∫ x in 0..r, weight x := by
    rw [intervalIntegral.integral_of_le hr.le,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x ↦ (weight_bounds x).1),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (weight_bounds x).1)]
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
    primitive_continuous.continuousOn _ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 hi)]
  · simp [primitive]
  · intro x hx
    rw [weight_small hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2.le.trans hs)]
    exact primitive_deriv hx.1

private lemma quotient_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ}
    (hr : 0 < r) (hs : r ≤ 1 / 2) :
    quotient μ (lpBall p) r = tentMass.toReal * (2 + Real.sin (Real.log r)) := by
  have he := enlarged_eq (lpBall p) (fun _ hb ↦ lpBall_fst_le hb) (lpBall_axis p) hr.le
  have hsub : halfPlane ⊆ enlarged (lpBall p) r := by
    rw [he]
    exact fun x hx ↦ (show x.1 ≤ 0 from hx).trans hr.le
  have hd : enlarged (lpBall p) r \ halfPlane = Prod.fst ⁻¹' Ioc 0 r := by
    rw [he]
    ext x
    change (x.1 ≤ r ∧ ¬ x.1 ≤ 0) ↔ 0 < x.1 ∧ x.1 ≤ r
    grind
  have hfin (s : Set (ℝ × ℝ)) : μ s ≠ ∞ :=
    ((measure_mono (subset_univ s)).trans_lt μ_finite).ne
  have hm : MeasurableSet halfPlane := measurable_fst measurableSet_Iic
  rw [quotient, ← ENNReal.toReal_sub_of_le (measure_mono hsub) (hfin (enlarged (lpBall p) r)),
    ← measure_sdiff hsub hm.nullMeasurableSet (hfin halfPlane), hd, mass _ measurableSet_Ioc,
    ENNReal.toReal_mul, horizontal_mass hr hs, primitive]
  field_simp

private lemma along (c : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp (c - n * (2 * Real.pi))) atTop (𝓝[>] (0 : ℝ)) := by
  have hb : Tendsto (fun n : ℕ ↦ c - n * (2 * Real.pi)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((c - b) / (2 * Real.pi))
    have hp : 0 < 2 * Real.pi := by positivity
    have hNb := (div_lt_iff₀ hp).mp hN
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hc hp.le]
  exact tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp hb,
    Eventually.of_forall fun n ↦ Real.exp_pos _⟩

private lemma along_limit (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    Tendsto (fun n : ℕ ↦ quotient μ (lpBall p) (Real.exp (c - n * (2 * Real.pi)))) atTop
      (𝓝 (tentMass.toReal * (2 + Real.sin c))) := by
  have ht := (along c).mono_right nhdsWithin_le_nhds
  have hl : ∀ᶠ n : ℕ in atTop, Real.exp (c - n * (2 * Real.pi)) < 1 / 2 :=
    ht.eventually_lt tendsto_const_nhds (by norm_num)
  apply tendsto_const_nhds.congr'
  filter_upwards [hl] with n hn
  rw [quotient_eq p (Real.exp_pos _) hn.le, Real.log_exp, Real.sin_sub_nat_mul_two_pi]

private theorem counterexample : type_of% @OMA.S_mo_242039.main := by
  refine ⟨isClosed_Iic.preimage continuous_fst,
    (convex_Iic (𝕜 := ℝ) (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ),
    density, density_continuous, density_nonneg, μ_finite, μ_positive, ?_⟩
  intro p hp
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  refine ⟨Metric.isClosed_closedBall.preimage (WithLp.prod_continuous_toLp p ℝ ℝ),
    (convex_closedBall (0 : WithLp p (ℝ × ℝ)) 1).linear_preimage
      (WithLp.linearEquiv p ℝ (ℝ × ℝ)).symm.toLinearMap, ?_⟩
  rintro ⟨L, hL⟩
  have h₁ := tendsto_nhds_unique (hL.comp (along 0)) (along_limit p 0)
  have h₂ := tendsto_nhds_unique (hL.comp (along (Real.pi / 2))) (along_limit p (Real.pi / 2))
  rw [Real.sin_zero, add_zero] at h₁
  rw [Real.sin_pi_div_two] at h₂
  have hmass := ENNReal.toReal_pos tentMass_pos.ne' tentMass_lt_top.ne
  linarith

end OMA.S_mo_242039

theorem OMA.solution : type_of% @OMA.S_mo_242039.main := OMA.S_mo_242039.counterexample
