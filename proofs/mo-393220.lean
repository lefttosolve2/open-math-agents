import OMAStatements.S_mo_393220

open MeasureTheory Set Filter OMA.S_mo_393220
open scoped ENNReal

private noncomputable abbrev δ : ℝ := 1/65536

private noncomputable def scaleAt (x : ℝ) := δ + max 0 x

private theorem scalePos (x : ℝ) : 0 < scaleAt x := by
  unfold scaleAt
  positivity

private noncomputable def B (x : ℝ) : ℝ ≃L[ℝ] ℝ where
  toFun y := scaleAt x * y
  invFun y := y / scaleAt x
  left_inv y := by field_simp [(scalePos x).ne']
  right_inv y := by field_simp [(scalePos x).ne']
  map_add' y z := mul_add _ _ _
  map_smul' a y := by simp [mul_left_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def refLaw : Measure ℝ := volume.restrict (Ioc 0 1)

private theorem integralRef (f : ℝ → ℝ) :
    (∫ x, f x ∂refLaw) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rfl

private theorem oscOrdered (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    δ * (f b - f a)^2 ≤ ∫ x in (0:ℝ)..1, ((δ+x) * deriv f x)^2 := by
  have dc : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  let t := δ * (f b - f a)
  let en := fun x : ℝ => ((δ+x) * deriv f x)^2
  let inv := fun x : ℝ => (δ+x)⁻¹^2
  have ec : Continuous en := by dsimp [en]; fun_prop
  have pos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < δ+x := by
    rw [uIcc_of_le hab] at hx
    have := hx.1; dsimp [δ]; linarith
  have ic : ContinuousOn inv (uIcc a b) := by
    apply ContinuousOn.pow
    exact (continuous_const.add continuous_id).continuousOn.inv₀ (fun x hx => (pos x hx).ne')
  have ii := ic.intervalIntegrable (μ := volume)
  have point (x : ℝ) (hx : x ∈ Icc a b) :
      2*t*deriv f x ≤ en x + t^2*inv x := by
    have p := pos x ((uIcc_of_le hab).symm ▸ hx)
    have young (d s t : ℝ) (hd : d ≠ 0) :
        2*t*s ≤ (d*s)^2+t^2*d⁻¹^2 := by
      have eqn : (d*s)^2+t^2*d⁻¹^2-2*t*s = (d*s-t/d)^2 := by
        field_simp
        <;> ring
      linarith only [eqn, sq_nonneg (d*s-t/d)]
    exact young _ _ _ p.ne'
  have q := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_const.mul dc).intervalIntegrable (μ := volume) ..)
    ((ec.intervalIntegrable (μ := volume) ..).add (ii.const_mul _)) point
  change (∫ x in a..b, (2*t)*deriv f x) ≤ (∫ x in a..b, en x + t^2*inv x) at q
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (ec.intervalIntegrable (μ := volume) ..) (ii.const_mul _), intervalIntegral.integral_const_mul] at q
  have diff : (∫ x in a..b, deriv f x) = f b - f a :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by norm_num) x)
      (dc.intervalIntegrable (μ := volume) ..)
  have iv : (∫ x in a..b, inv x) = -(δ+b)⁻¹ + (δ+a)⁻¹ := by
    have der (x : ℝ) (hx : x ∈ uIcc a b) :
        HasDerivAt (fun z : ℝ => -(δ+z)⁻¹) (inv x) x := by
      have nz := (pos x hx).ne'
      clear q diff point ii ic ec dc pos ha hab hb hf hx
      change HasDerivAt (fun z : ℝ => -(δ+z)⁻¹) ((δ+x)⁻¹^2) x
      have calcD := (((hasDerivAt_id x).const_add δ).inv nz).neg
      change HasDerivAt (fun z : ℝ => -(δ+z)⁻¹) (-(-(1:ℝ)/(δ+x)^2)) x at calcD
      convert calcD using 1 <;> field_simp <;> ring
    simpa [sub_eq_add_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt der ii
  have iBound : (∫ x in a..b, inv x) ≤ δ⁻¹ := by
    rw [iv]
    have da : 0 < δ+a := by dsimp [δ]; linarith
    have db : 0 < δ+b := by dsimp [δ]; linarith
    have hrec : (δ+a)⁻¹ ≤ δ⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith [inv_pos.mpr db]
  have eBound := intervalIntegral.integral_mono_interval (μ := volume) ha hab hb
    (Filter.Eventually.of_forall (fun x => sq_nonneg ((δ+x)*deriv f x))) (ec.intervalIntegrable (μ := volume) ..)
  rw [diff] at q
  have qq := mul_le_mul_of_nonneg_left iBound (sq_nonneg t)
  dsimp [t,δ] at qq q ⊢
  change (∫ x in a..b, en x) ≤ (∫ x in (0:ℝ)..1, en x) at eBound
  change (1/65536:ℝ)*(f b - f a)^2 ≤ ∫ x in (0:ℝ)..1, en x
  linarith

private theorem smoothBound (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hn : (∫ x, f x^2 ∂refLaw) = 1) :
    (∫ x, f x^2 * Real.log (f x^2) ∂refLaw) ≤
      (2/(δ/2)) * ∫ x, ‖B x (gradient f x)‖^2 ∂refLaw := by
  rw [integralRef] at hn
  rw [integralRef, integralRef]
  let E := ∫ x in (0:ℝ)..1, ((δ+x) * deriv f x)^2
  have sqc : Continuous (fun x => f x ^ 2) := hf.continuous.pow 2
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) sqc.continuousOn
  let m := f a ^ 2
  have point (x : ℝ) (hx : x ∈ Icc 0 1) :
      f x ^ 2 * Real.log (f x ^ 2) ≤
        (4*(E/δ)+2*m-1)*f x^2-m^2 := by
    have osc : δ*(f x-f a)^2 ≤ E := by
      rcases le_total a x with l | l
      · exact oscOrdered f hf ha.1 l hx.2
      · have := oscOrdered f hf hx.1 l ha.2
        convert this using 1 <;> ring
    have d : (f x-f a)^2 ≤ E/δ := (le_div_iff₀ (by norm_num : 0 < δ)).mpr (by linarith)
    have mm : f a^2 ≤ f x^2 := hm hx
    have d2 : (f x+f a)^2 ≤ 4*f x^2 := by nlinarith [sq_nonneg (f x-f a)]
    have prod := mul_le_mul d d2 (sq_nonneg _) ((sq_nonneg _).trans d)
    have lg : f x^2 * Real.log (f x^2) ≤ f x^2 * (f x^2 - 1) := by
      by_cases zero : f x = 0
      · simp [zero]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (sq_pos_of_ne_zero zero))
        (sq_nonneg _)
    dsimp [m]
    nlinarith only [prod,lg]
  have upper := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    ((Real.continuous_mul_log.comp sqc).intervalIntegrable (μ := volume) ..)
    (((continuous_const.mul sqc).sub continuous_const).intervalIntegrable (μ := volume) ..) point
  change (∫ x in (0:ℝ)..1, f x^2 * Real.log (f x^2)) ≤ (∫ x in (0:ℝ)..1, (4*(E/δ)+2*m-1)*f x^2-m^2) at upper
  have ii₁ : IntervalIntegrable (fun x : ℝ => (4*(E/δ)+2*m-1)*f x^2) volume 0 1 :=
    (continuous_const.mul sqc).intervalIntegrable ..
  have ii₂ : IntervalIntegrable (fun _ : ℝ => m^2) volume 0 1 :=
    continuous_const.intervalIntegrable ..
  rw [intervalIntegral.integral_sub ii₁ ii₂, intervalIntegral.integral_const_mul, hn,
    intervalIntegral.integral_const] at upper
  have repr : (∫ x in (0:ℝ)..1, ‖B x (gradient f x)‖^2) = E := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    change ‖scaleAt x * gradient f x‖ ^ 2 = _
    rw [gradient_eq_deriv', Real.norm_eq_abs, sq_abs]
    simp [scaleAt,max_eq_right hx.1]
  rw [repr]
  norm_num [δ, smul_eq_mul] at upper ⊢
  nlinarith [sq_nonneg (m-1)]

private noncomputable def dens : ℝ → ℝ := (Ioc 0 δ).indicator (fun _ => 65536)

private theorem prob : IsProbabilityMeasure refLaw := by
  constructor
  norm_num [refLaw,Real.volume_Ioc]

private theorem normalizedEntropy {h : ℝ → ℝ} (hi : Integrable h refLaw)
    (hp : ∀ x, 0 ≤ h x) (hn : (∫ x, h x ∂refLaw) = 1)
    (hl : Integrable (fun x => h x * Real.log (h x)) refLaw) :
    (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (h x)) ∂refLaw) =
    ENNReal.ofReal (∫ x, h x * Real.log (h x) ∂refLaw) := by
  letI := prob
  have hk : Integrable (fun x => InformationTheory.klFun (h x)) refLaw :=
    (hl.add (integrable_const 1)).sub hi
  rw [← ofReal_integral_eq_lintegral_ofReal hk
    (ae_of_all _ fun x => InformationTheory.klFun_nonneg (hp x))]
  congr 1
  change (∫ x, (h x * Real.log (h x) + 1) - h x ∂refLaw) = _
  have ha : Integrable (fun x => h x * Real.log (h x) + 1) refLaw := hl.add (integrable_const 1)
  rw [integral_sub ha hi, integral_add hl (integrable_const 1), hn]
  simp

private theorem weighted : weightedLSI refLaw B (δ/2) := by
  intro h _ _ _ _ f hf hs hn hlim
  letI := prob
  let K := fun n (x : ℝ) => ENNReal.ofReal (InformationTheory.klFun (f n x ^ 2))
  calc
    _ = ∫⁻ x, liminf (fun n => K n x) atTop ∂refLaw := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with x hx
      exact ((ENNReal.continuous_ofReal.comp InformationTheory.continuous_klFun).continuousAt.tendsto.comp hx).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le (fun n =>
      (ENNReal.continuous_ofReal.comp (InformationTheory.continuous_klFun.comp
        ((hf n).continuous.pow 2))).measurable)
    _ ≤ _ := by
      refine liminf_le_liminf ?_ (isBounded_ge_of_bot ..) (isCobounded_ge_of_top ..)
      apply Filter.Eventually.of_forall
      intro n
      let g := f n
      have sqc : Continuous (fun x => g x ^ 2) := (hf n).continuous.pow 2
      have hc : Continuous (fun x => g x ^ 2 * Real.log (g x ^ 2)) :=
        Real.continuous_mul_log.comp sqc
      have onLaw {q : ℝ → ℝ} (hq : Continuous q) : Integrable q refLaw := by
        apply hq.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      change (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (g x ^ 2)) ∂refLaw) ≤ _
      rw [normalizedEntropy (onLaw sqc) (fun x => sq_nonneg _) (hn n) (onLaw hc)]
      have gc : Continuous (fun x => ‖B x (gradient g x)‖ ^ 2) := by
        change Continuous (fun x => ‖(δ + max 0 x) * gradient g x‖ ^ 2)
        simp only [gradient_eq_deriv']
        exact (((continuous_const.add (continuous_const.max continuous_id)).mul
          ((hf n).continuous_deriv (by norm_num))).norm.pow 2)
      rw [← ofReal_integral_eq_lintegral_ofReal (onLaw gc) (ae_of_all _ fun x => sq_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (smoothBound g (hf n) (hn n))

private theorem densMeas : Measurable dens := measurable_const.indicator measurableSet_Ioc

private theorem densPos (x : ℝ) : 0 ≤ dens x :=
  Set.indicator_nonneg (fun _ _ => by norm_num) x

private theorem massSmall : refLaw (Ioc 0 δ) = ENNReal.ofReal δ := by
  have le : Ioc (0:ℝ) δ ⊆ Ioc 0 1 := Ioc_subset_Ioc le_rfl (by norm_num)
  rw [refLaw, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr le, Real.volume_Ioc, sub_zero]

private theorem densInt : Integrable dens refLaw := by
  letI := prob
  exact (integrable_const _).indicator measurableSet_Ioc

private theorem densOne : (∫ x, dens x ∂refLaw) = 1 := by
  rw [dens, integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def, massSmall]
  norm_num [δ,smul_eq_mul]

private theorem densLog : (fun x => dens x * Real.log (dens x)) =
    (Ioc 0 δ).indicator (fun _ => 65536 * Real.log 65536) := by
  funext x
  by_cases h : x ∈ Ioc 0 δ
  · simp only [dens, Set.indicator_of_mem h]
  · simp only [dens, Set.indicator_of_notMem h, zero_mul]

private theorem entropy : (∫ x, dens x * Real.log (dens x) ∂refLaw) ≤ 16 := by
  rw [densLog, integral_indicator measurableSet_Ioc, setIntegral_const, measureReal_def, massSmall]
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have eqn : Real.log 65536 = 16 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 16 using 1 <;> norm_num
  rw [eqn]
  norm_num [δ,smul_eq_mul] at *
  linarith

private theorem costLower :
    ENNReal.ofReal (33554432 : ℝ) ≤ cost B
      (refLaw.withDensity fun x => ENNReal.ofReal (dens x)) refLaw := by
  apply le_iInf; intro γ
  apply le_iInf; intro hx
  apply le_iInf; intro hy
  have supp : ∀ᵐ z ∂γ, z.1 ∈ Ioc 0 δ := by
    apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioc).mp
    rw [hx]
    apply (ae_withDensity_iff (μ := refLaw) (f := fun x => ENNReal.ofReal (dens x)) (ENNReal.measurable_ofReal.comp densMeas)).mpr
    apply Filter.Eventually.of_forall
    intro x hn
    by_contra h
    change x ∉ Ioc 0 δ at h
    simp only [dens, Set.indicator_of_notMem h, ENNReal.ofReal_zero, ne_eq, not_true_eq_false] at hn
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioc (1/2:ℝ) 1
  have meas : MeasurableSet S := measurable_snd measurableSet_Ioc
  have mass : γ S = ENNReal.ofReal (1/2:ℝ) := by
    rw [show γ S = (γ.map Prod.snd) (Ioc (1/2:ℝ) 1) from
      (Measure.map_apply measurable_snd measurableSet_Ioc).symm, hy]
    have sub : Ioc (1/2:ℝ) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc (by norm_num) le_rfl
    rw [refLaw, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr sub, Real.volume_Ioc]
    norm_num
  have lb : (∫⁻ z, S.indicator (fun _ => ENNReal.ofReal (67108864:ℝ)) z ∂γ) ≤
      ∫⁻ z, ENNReal.ofReal (‖(B z.1).symm (z.1-z.2)‖ ^ 2) ∂γ := by
    apply lintegral_mono_ae
    filter_upwards [supp] with z hz
    by_cases mem : z ∈ S
    · rw [Set.indicator_of_mem mem]
      apply ENNReal.ofReal_le_ofReal
      change (67108864:ℝ) ≤ ‖(z.1-z.2)/scaleAt z.1‖^2
      have yz : (1/2:ℝ) < z.2 := mem.1
      have xp : 0 < z.1 := hz.1
      have xu : z.1 ≤ (1/65536:ℝ) := hz.2
      have neg : (z.1-z.2)/scaleAt z.1 ≤ -8192 := by
        apply (div_le_iff₀ (scalePos _)).mpr
        rw [scaleAt,max_eq_right xp.le]
        dsimp [δ]; linarith
      rw [Real.norm_eq_abs,sq_abs]
      nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤8192) (show 8192 ≤ -((z.1-z.2)/scaleAt z.1) by linarith)]
    · simp [mem]
  rw [lintegral_indicator_const meas, mass, ← ENNReal.ofReal_mul (by norm_num)] at lb
  norm_num at lb ⊢
  exact lb

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393220.main) := by
  intro h
  letI := prob
  let ρ := refLaw.withDensity (fun x => ENNReal.ofReal (dens x))
  have rac : ρ ≪ refLaw := withDensity_absolutelyContinuous _ _
  letI rprob : IsProbabilityMeasure ρ := by
    constructor
    rw [show ρ Set.univ = ∫⁻ x, ENNReal.ofReal (dens x) ∂refLaw by simp [ρ, withDensity_apply],
      ← ofReal_integral_eq_lintegral_ofReal densInt (ae_of_all _ densPos), densOne]
    norm_num
  have kl : InformationTheory.klDiv ρ refLaw ≤ ENNReal.ofReal 16 := by
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac rac]
    have rder := Measure.rnDeriv_withDensity refLaw (ENNReal.measurable_ofReal.comp densMeas)
    have eqn : (∫⁻ x, ENNReal.ofReal (InformationTheory.klFun ((ρ.rnDeriv refLaw x).toReal)) ∂refLaw) =
        ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (dens x)) ∂refLaw := by
      apply lintegral_congr_ae
      filter_upwards [rder] with x hx
      change ρ.rnDeriv refLaw x = ENNReal.ofReal (dens x) at hx
      rw [hx, ENNReal.toReal_ofReal (densPos x)]
    rw [eqn, normalizedEntropy densInt densPos densOne (by
      rw [densLog]; exact (integrable_const _).indicator measurableSet_Ioc)]
    exact ENNReal.ofReal_le_ofReal entropy
  have q := h ℝ refLaw prob Measure.absolutelyContinuous_restrict B
    (fun v => by change Measurable (fun x => scaleAt x * v); unfold scaleAt; fun_prop)
    (fun x v w => by
      change (inner ℝ (scaleAt x*v) w) = inner ℝ v (scaleAt x*w)
      simp only [Real.inner_apply]
      ring)
    (δ/2) (by norm_num) weighted ρ rprob (rac.trans Measure.absolutelyContinuous_restrict)
  have low := show ENNReal.ofReal ((δ/2)/2) * ENNReal.ofReal 33554432 ≤ ENNReal.ofReal ((δ/2)/2) * cost B ρ refLaw from mul_le_mul_right costLower _
  have clash := low.trans (q.trans kl)
  rw [← ENNReal.ofReal_mul (by norm_num)] at clash
  norm_num [δ] at clash
