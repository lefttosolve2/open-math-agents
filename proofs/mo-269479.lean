import OMAStatements.S_mo_269479
import Mathlib

open scoped FourierTransform

namespace OMA.MO269479

open MeasureTheory Complex Filter Topology

abbrev V := EuclideanSpace ℝ (Fin 2)

theorem key' (F g : V → ℂ) (gint : Integrable g)
    (hs : tsupport g ⊆ Metric.ball 0 1) (inv : 𝓕⁻ g = F) (x0 : V)
    (hz : ∀ᶠ x in 𝓝 x0, F x = 0) (y : V) : F y = 0 := by
  have gzero : ∀ v : V, 1 ≤ ‖v‖ → g v = 0 := by
    intro v hv
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have := hs h
    rw [Metric.mem_ball, dist_zero_right] at this
    linarith
  set w := y - x0 with hw
  set Φ : ℂ → ℂ := fun z => ∫ v : V,
    cexp (2 * Real.pi * I * ((inner ℝ v x0 : ℝ) + z * (inner ℝ v w : ℝ))) * g v with hΦ
  have hΦreal : ∀ t : ℝ, Φ t = F (x0 + t • w) := by
    intro t
    rw [← inv, Real.fourierInv_eq']
    simp only [hΦ, smul_eq_mul]
    congr 1
    ext v
    congr 1
    congr 1
    rw [inner_add_right, inner_smul_right]
    push_cast
    ring
  -- bound constant
  have hbound : ∀ z0 : ℂ, ∀ z ∈ Metric.ball z0 1, ∀ v : V,
      ‖cexp (2 * Real.pi * I * ((inner ℝ v x0 : ℝ) + z * (inner ℝ v w : ℝ)))‖ * ‖g v‖ ≤
        Real.exp (2 * Real.pi * ((|z0.im| + 1) * ‖w‖)) * ‖g v‖ := by
    intro z0 z hz v
    by_cases hv : ‖v‖ < 1
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (2 * Real.pi * I * ((inner ℝ v x0 : ℝ) + z * (inner ℝ v w : ℝ))).re
          = -(2 * Real.pi * (z.im * inner ℝ v w)) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      have h1 : |inner ℝ v w| ≤ ‖w‖ := by
        calc |inner ℝ v w| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
          _ ≤ 1 * ‖w‖ := by gcongr
          _ = ‖w‖ := one_mul _
      have h2 : |z.im| ≤ |z0.im| + 1 := by
        have : ‖z - z0‖ < 1 := by simpa [dist_eq_norm] using hz
        have h3 : |(z - z0).im| ≤ ‖z - z0‖ := Complex.abs_im_le_norm _
        rw [Complex.sub_im] at h3
        have := abs_sub_abs_le_abs_sub z.im z0.im
        linarith
      have h4 : |z.im * inner ℝ v w| ≤ (|z0.im| + 1) * ‖w‖ := by
        rw [abs_mul]
        exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      have h5 := neg_abs_le (z.im * inner ℝ v w)
      have hpi := Real.pi_pos
      nlinarith
    · rw [gzero v (not_lt.mp hv)]
      simp
  have hdiff : Differentiable ℂ Φ := by
    intro z0
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V))
      (F := fun z v => cexp (2 * Real.pi * I * ((inner ℝ v x0 : ℝ) + z * (inner ℝ v w : ℝ))) * g v)
      (F' := fun z v => cexp (2 * Real.pi * I * ((inner ℝ v x0 : ℝ) + z * (inner ℝ v w : ℝ))) *
          (2 * Real.pi * I * (inner ℝ v w : ℝ)) * g v)
      (x₀ := z0) (s := Metric.ball z0 1)
      (bound := fun v => (2 * Real.pi * ‖w‖) *
        (Real.exp (2 * Real.pi * ((|z0.im| + 1) * ‖w‖)) * ‖g v‖))
      (Metric.ball_mem_nhds z0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · exact key.2.differentiableAt
    · filter_upwards with z
      apply AEStronglyMeasurable.mul _ gint.aestronglyMeasurable
      apply Continuous.aestronglyMeasurable
      apply Continuous.cexp
      apply Continuous.mul continuous_const
      apply Continuous.add
      · exact continuous_ofReal.comp (continuous_id.inner continuous_const)
      · exact continuous_const.mul (continuous_ofReal.comp (continuous_id.inner continuous_const))
    · apply Integrable.mono' ((gint.norm.const_mul
        (Real.exp (2 * Real.pi * ((|z0.im| + 1) * ‖w‖)))))
      · apply AEStronglyMeasurable.mul _ gint.aestronglyMeasurable
        apply Continuous.aestronglyMeasurable
        apply Continuous.cexp
        apply Continuous.mul continuous_const
        apply Continuous.add
        · exact continuous_ofReal.comp (continuous_id.inner continuous_const)
        · exact continuous_const.mul (continuous_ofReal.comp (continuous_id.inner continuous_const))
      · filter_upwards with v
        rw [norm_mul]
        exact hbound z0 z0 (Metric.mem_ball_self one_pos) v
    · apply AEStronglyMeasurable.mul _ gint.aestronglyMeasurable
      apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · apply Continuous.cexp
        apply Continuous.mul continuous_const
        apply Continuous.add
        · exact continuous_ofReal.comp (continuous_id.inner continuous_const)
        · exact continuous_const.mul (continuous_ofReal.comp (continuous_id.inner continuous_const))
      · exact continuous_const.mul (continuous_ofReal.comp (continuous_id.inner continuous_const))
    · filter_upwards with v
      intro z hz
      by_cases hv : ‖v‖ < 1
      · have hb := hbound z0 z hz v
        have h1 : |inner ℝ v w| ≤ ‖w‖ := by
          calc |inner ℝ v w| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
            _ ≤ 1 * ‖w‖ := by gcongr
            _ = ‖w‖ := one_mul _
        have hn : ‖(2 * Real.pi * I * (inner ℝ v w : ℝ) : ℂ)‖ ≤ 2 * Real.pi * ‖w‖ := by
          rw [norm_mul, norm_mul, norm_mul]
          simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, mul_one]
          have := Real.pi_pos
          nlinarith
        calc ‖cexp (2 * Real.pi * I * ((inner ℝ v x0 : ℝ) + z * (inner ℝ v w : ℝ))) *
              (2 * Real.pi * I * (inner ℝ v w : ℝ)) * g v‖
            = ‖(2 * Real.pi * I * (inner ℝ v w : ℝ) : ℂ)‖ *
              (‖cexp (2 * Real.pi * I * ((inner ℝ v x0 : ℝ) + z * (inner ℝ v w : ℝ)))‖ * ‖g v‖) := by
              rw [norm_mul, norm_mul]; ring
          _ ≤ (2 * Real.pi * ‖w‖) * (Real.exp (2 * Real.pi * ((|z0.im| + 1) * ‖w‖)) * ‖g v‖) :=
              mul_le_mul hn hb (by positivity) (by positivity)
      · rw [gzero v (not_lt.mp hv)]
        simp only [mul_zero, norm_zero]
        positivity
    · exact (gint.norm.const_mul _).const_mul _
    · filter_upwards with v
      intro z _
      have h1 : HasDerivAt (fun z : ℂ => 2 * Real.pi * I * ((inner ℝ v x0 : ℝ) + z * (inner ℝ v w : ℝ)))
          (2 * Real.pi * I * (1 * (inner ℝ v w : ℝ))) z :=
        (((hasDerivAt_id z).mul_const ((inner ℝ v w : ℝ) : ℂ)).const_add _).const_mul _
      have h2 := (h1.cexp).mul_const (g v)
      simpa only [one_mul] using h2
  have hana : AnalyticOnNhd ℂ Φ Set.univ := fun z _ => hdiff.analyticAt z
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Φ (t : ℂ) = 0 := by
    have hcont : Continuous (fun t : ℝ => x0 + t • w) := continuous_const.add
      (continuous_id.smul continuous_const)
    have h0 : (fun t : ℝ => x0 + t • w) 0 = x0 := by simp
    have := hcont.continuousAt (x := 0)
    rw [ContinuousAt] at this
    simp only [zero_smul, add_zero] at this
    filter_upwards [this.eventually hz] with t ht
    rw [hΦreal]
    exact ht
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Φ z = 0 := by
    have h1 : ∃ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), Φ (t : ℂ) = 0 :=
      (eventually_nhdsWithin_of_eventually_nhds hev).frequently
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have := (continuous_ofReal.tendsto (0 : ℝ))
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    exact h2.frequently h1
  have hall := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq
  have := hall (Set.mem_univ (1 : ℂ))
  have h1 := hΦreal 1
  simp only [ofReal_one] at h1
  rw [h1] at this
  simpa [hw] using this

theorem key (F : V → ℂ) (hc : Continuous F) (hi : Integrable F)
    (hs : tsupport (𝓕 F) ⊆ Metric.ball 0 1) (x0 : V) (hz : ∀ᶠ x in 𝓝 x0, F x = 0) (y : V) :
    F y = 0 := by
  have gcont : Continuous (𝓕 F) := by
    show Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) F)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by simpa using continuous_inner) hi
  have gcpt : HasCompactSupport (𝓕 F) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport _)
      (hs.trans Metric.ball_subset_closedBall)
  have gint : Integrable (𝓕 F) := gcont.integrable_of_hasCompactSupport gcpt
  exact key' F (𝓕 F) gint hs (hc.fourierInv_fourier_eq hi gint) x0 hz y

theorem geom (δ : ℝ) (hδ : 0 < δ) (x : V)
    (hx : x ∈ Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : V) (min (1/2) (δ/2))) :
    ¬ (δ < |inner ℝ x OMA.S_mo_269479.e1| / ‖x‖) := by
  set x0 : V := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hx0
  have hd : ‖x - x0‖ < min (1/2) (δ/2) := by simpa [dist_eq_norm] using hx
  have hd1 : ‖x - x0‖ < 1/2 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : ‖x - x0‖ < δ/2 := lt_of_lt_of_le hd (min_le_right _ _)
  have hn0 : ‖x0‖ = 1 := by simp [hx0]
  have hne1 : ‖OMA.S_mo_269479.e1‖ = 1 := by simp [OMA.S_mo_269479.e1]
  have hin0 : inner ℝ x0 OMA.S_mo_269479.e1 = 0 := by
    simp [hx0, OMA.S_mo_269479.e1, EuclideanSpace.inner_single_right]
  have hinner : |inner ℝ x OMA.S_mo_269479.e1| ≤ ‖x - x0‖ := by
    have : inner ℝ x OMA.S_mo_269479.e1 = inner ℝ (x - x0) OMA.S_mo_269479.e1 := by
      rw [inner_sub_left, hin0, sub_zero]
    rw [this]
    calc |inner ℝ (x - x0) OMA.S_mo_269479.e1| ≤ ‖x - x0‖ * ‖OMA.S_mo_269479.e1‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖x - x0‖ := by rw [hne1, mul_one]
  have hxn : 1/2 < ‖x‖ := by
    have := norm_sub_norm_le x0 x
    rw [norm_sub_rev] at this
    linarith
  rw [not_lt, div_le_iff₀ (by linarith)]
  nlinarith

end OMA.MO269479

open OMA.MO269479 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269479.main) := by
  rintro ⟨δ, hδ, f, hsm, ⟨x1, hx1⟩, -, hvan, hspec⟩
  set F : V → ℂ := fun x => (f x : ℂ) with hF
  have hc : Continuous F := Complex.continuous_ofReal.comp hsm.continuous
  have hz : ∀ᶠ x in nhds (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : V), F x = 0 := by
    have : Metric.ball (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : V) (min (1/2) (δ/2)) ∈
        nhds (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : V) :=
      Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [this] with x hx
    simp only [hF, hvan x (geom δ hδ x hx), Complex.ofReal_zero]
  have : F x1 = 0 := by
    rcases hspec with ⟨hint, hsupp⟩ | ⟨g, hg, hgs, hfg⟩
    · exact key F hc hint.ofReal hsupp _ hz x1
    · exact key' F g hg hgs (funext fun x => (hfg x).symm) _ hz x1
  simp only [hF, Complex.ofReal_eq_zero] at this
  exact hx1 this
