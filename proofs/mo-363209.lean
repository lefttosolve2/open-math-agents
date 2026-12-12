import OMAStatements.S_mo_363209

open OMA.S_mo_363209
open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_363209.main := by
  intro Ω _ P _ B hB hm hc σ β _hs hb hb'
  -- Joint Gaussianity and zero cross-covariance give independence of the bridge.
  let X : unitInterval → Ω → ℝ := fun t ω => B (time t) ω - t.val * B 1 ω
  let Y : Unit → Ω → ℝ := fun _ => B 1
  have g := hB.toIsPreBrownianReal.isGaussianProcess
  have gj : IsGaussianProcess (Sum.elim X Y) P := by
    apply g.of_isGaussianProcess
    rintro (t | u)
    · let J : Finset ℝ≥0 := {time t, 1}
      refine ⟨J, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
        ⟨time t, by simp [J]⟩ - t.val • ContinuousLinearMap.proj ⟨1, by simp [J]⟩, ?_⟩
      intro ω
      rfl
    · refine ⟨{1}, ContinuousLinearMap.proj ⟨1, by simp⟩, ?_⟩
      intro ω
      rfl
  have mx : ∀ t, Measurable (X t) := fun t =>
    (hm _).sub (measurable_const.mul (hm _))
  have hi := gj.indepFun_of_covariance_eq_zero (fun t => (mx t).aemeasurable)
    (fun _ => (hm 1).aemeasurable) (by
      intro t u
      have lp := fun t => (g.hasGaussianLaw_eval t).memLp_two
      change cov[B (time t) - (fun ω => t.val * B 1 ω), B 1; P] = 0
      rw [covariance_sub_left (lp _) ((lp 1).const_mul _) (lp 1),
        covariance_const_mul_left, hB.toIsPreBrownianReal.covariance_eval,
        hB.toIsPreBrownianReal.covariance_eval, min_eq_left (show time t ≤ 1 from t.property.2)]
      simp [time]
      exact sub_self _)
  let : MeasurableSpace C(unitInterval, ℝ) :=
    MeasurableSpace.comap (fun f : C(unitInterval, ℝ) => (f : unitInterval → ℝ)) inferInstance
  let D : Ω → C(unitInterval, ℝ) := fun ω => ⟨fun t => X t ω, by
    have ct : Continuous time := continuous_subtype_val.subtype_mk _
    exact ((hc ω).comp ct).sub (continuous_subtype_val.mul continuous_const)⟩
  have md : Measurable D := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
    exact (measurable_iff_comap_le.mp (measurable_pi_lambda _ mx))
  have hi' : IndepFun (endpoint B σ) D P := by
    have hi'' : IndepFun D (fun ω u => Y u ω) P := by
      unfold IndepFun Kernel.IndepFun
      rw [MeasurableSpace.comap_comp]
      exact hi
    exact hi''.symm.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_pi_apply ()))) measurable_id
  -- Jensen and the Gaussian moment generating function bound each pinned moment.
  constructor
  · intro z _hz
    let p := 1 / (1 - β)
    have hp : 1 ≤ p := (le_div_iff₀ (by linarith : 0 < 1 - β)).mpr (by linarith)
    have cp := Real.continuous_rpow_const (show 0 ≤ p by linarith)
    let f := fun (ω : Ω) (t : unitInterval) =>
      Real.exp (σ * X t ω + t.val * Real.log z)
    have cf : ∀ ω, Continuous (f ω) := fun ω =>
      ((continuous_const.mul (D ω).continuous).add
        (continuous_subtype_val.mul continuous_const)).rexp
    have mf' : Measurable (Function.uncurry f) := by
      have h : Measurable (Function.uncurry (fun t ω => f ω t)) := by
        apply measurable_uncurry_of_continuous_of_measurable cf
        intro t
        exact Real.measurable_exp.comp ((measurable_const.mul (mx t)).add measurable_const)
      exact h.comp measurable_swap
    let q := fun ω t => ENNReal.ofReal (f ω t ^ p)
    have mq : Measurable (Function.uncurry q) :=
      (mf'.pow measurable_const).ennreal_ofReal
    let bound := fun t : unitInterval => Real.exp (t.val * Real.log z * p) *
      Real.exp ((t.val - t.val * t.val) * (σ * p) ^ 2 / 2)
    have cb : Continuous bound := by unfold bound; fun_prop
    have ib : Integrable bound := cb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine lt_of_le_of_lt (b := ∫⁻ ω, ∫⁻ t, q ω t ∂volume ∂P) ?_ ?_
    · apply lintegral_mono
      intro ω
      have i := (cf ω).integrable_of_hasCompactSupport (μ := volume)
        (HasCompactSupport.of_compactSpace _)
      have j := (cp.comp (cf ω)).integrable_of_hasCompactSupport (μ := volume)
        (HasCompactSupport.of_compactSpace _)
      have pos : ∀ t, 0 ≤ f ω t := fun t => (Real.exp_pos _).le
      have le := (convexOn_rpow hp).map_integral_le cp.continuousOn isClosed_Ici
        (Filter.Eventually.of_forall pos) i j
      exact (ENNReal.ofReal_le_ofReal le).trans_eq
        (ofReal_integral_eq_lintegral_ofReal j
          (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (pos t) _))
    · rw [lintegral_lintegral_swap mq.aemeasurable]
      refine lt_of_eq_of_lt (b := ENNReal.ofReal (∫ t, bound t)) ?_ ENNReal.ofReal_lt_top
      rw [ofReal_integral_eq_lintegral_ofReal ib (Filter.Eventually.of_forall
        fun t => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      apply lintegral_congr
      intro t
      have gx : HasGaussianLaw (X t) P := gj.hasGaussianLaw_eval (.inl t)
      have mean : (∫ ω, X t ω ∂P) = 0 := by
        unfold X
        rw [integral_sub (hB.toIsPreBrownianReal.integrable_eval _)
          ((hB.toIsPreBrownianReal.integrable_eval 1).const_mul _), integral_const_mul,
          hB.toIsPreBrownianReal.integral_eval, hB.toIsPreBrownianReal.integral_eval]
        ring
      have vr : Var[X t; P] = t.val - t.val * t.val := by
        have lp := fun s => (g.hasGaussianLaw_eval s).memLp_two
        rw [← covariance_self (mx t).aemeasurable]
        change cov[B (time t) - (fun ω => t.val * B 1 ω), X t; P] = _
        rw [covariance_sub_left (lp _) ((lp 1).const_mul _) gx.memLp_two,
          covariance_const_mul_left]
        change cov[B (time t), B (time t) - (fun ω => t.val * B 1 ω); P] -
          t.val * cov[B 1, B (time t) - (fun ω => t.val * B 1 ω); P] = _
        have ht : time t ≤ 1 := t.property.2
        rw [covariance_sub_right (lp _) (lp _) ((lp 1).const_mul _),
          covariance_sub_right (lp _) (lp _) ((lp 1).const_mul _),
          covariance_const_mul_right, covariance_const_mul_right]
        simp only [hB.toIsPreBrownianReal.covariance_eval, min_self, min_eq_left ht,
          min_eq_right ht, NNReal.coe_one]
        change t.val - t.val * t.val - t.val * (t.val - t.val * 1) = _
        ring
      have mg := mgf_gaussianReal gx.map_eq_gaussianReal (σ * p)
      rw [mean, Real.coe_toNNReal _ (variance_nonneg _ _), vr, zero_mul, zero_add] at mg
      let a := fun ω => Real.exp (σ * p * X t ω)
      have ia : Integrable a P := by
        by_contra h
        change (∫ ω, a ω ∂P) = _ at mg
        rw [integral_undef h] at mg
        exact (Real.exp_pos _).ne mg
      have eq : (fun ω => q ω t) = (fun ω => ENNReal.ofReal (Real.exp (t.val * Real.log z * p) * a ω)) := by
        funext ω
        unfold q f a
        rw [← Real.exp_mul, ← Real.exp_add]
        congr 2
        ring
      change (∫⁻ ω, q ω t ∂P) = _
      rw [eq]
      rw [← ofReal_integral_eq_lintegral_ofReal (ia.const_mul _)
        (Filter.Eventually.of_forall fun ω => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        integral_const_mul]
      change (∫ ω, a ω ∂P) = _ at mg
      rw [mg]
  -- Disintegrate the joint law by integrating against the independent bridge law.
  have mz : Measurable (endpoint B σ) := Real.measurable_exp.comp (measurable_const.mul (hm 1))
  let F : ℝ × C(unitInterval, ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((∫ t : unitInterval, Real.exp (σ * p.2 t + t.val * Real.log p.1)) ^
      (1 / (1 - β)))
  have mf : Measurable F := by
    let u := fun (t : unitInterval) (p : ℝ × C(unitInterval, ℝ)) =>
      Real.exp (σ * p.2 t + t.val * Real.log p.1)
    have me : Measurable (fun f : C(unitInterval, ℝ) => (f : unitInterval → ℝ)) :=
      measurable_iff_comap_le.mpr le_rfl
    have mu : Measurable (Function.uncurry u) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro p
        exact ((continuous_const.mul p.2.continuous).add
          (continuous_subtype_val.mul continuous_const)).rexp
      · intro t
        exact Real.measurable_exp.comp ((measurable_const.mul
          ((measurable_pi_apply t).comp (me.comp measurable_snd))).add
            (measurable_const.mul (Real.measurable_log.comp measurable_fst)))
    have ma : Measurable (Function.uncurry (fun p t => u t p)) := mu.comp measurable_swap
    exact (ma.stronglyMeasurable.integral_prod_right.measurable.pow measurable_const).ennreal_ofReal
  have eqf : formula P B σ β = fun z => ∫⁻ d, F (z,d) ∂P.map D := by
    funext z
    exact (lintegral_map (μ := P) (f := fun d => F (z,d))
      (mf.comp (measurable_const.prodMk measurable_id)) md).symm
  rw [eqf]
  refine ⟨Measurable.lintegral_prod_right (f := fun z d => F (z,d)) mf, ?_⟩
  intro s ms
  let G := (Prod.fst ⁻¹' s : Set (ℝ × C(unitInterval, ℝ))).indicator F
  have mg : Measurable G := mf.indicator (measurable_fst ms)
  rw [← lintegral_indicator (mz ms), ← lintegral_indicator ms]
  trans ∫⁻ p, G p ∂(P.map (endpoint B σ)).prod (P.map D)
  · rw [← hi'.map_prod_eq_prod_map_map mz.aemeasurable md.aemeasurable,
        lintegral_map mg (mz.prodMk md)]
    apply lintegral_congr
    intro ω
    have e : OMA.S_mo_363209.moment B σ β ω = F (endpoint B σ ω, D ω) := by
      simp only [OMA.S_mo_363209.moment, F, D, X, endpoint, Real.log_exp]
      congr 3
      funext t
      simp only [ContinuousMap.coe_mk]
      congr 1
      ring
    by_cases h : endpoint B σ ω ∈ s <;> simp [G, Set.indicator, h, e]
  · rw [lintegral_prod G mg.aemeasurable]
    apply lintegral_congr
    intro z
    by_cases h : z ∈ s <;> simp [G, Set.indicator, h]
