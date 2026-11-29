import OMAStatements.S_arxiv_2601_17541

open OMA.S_arxiv_2601_17541 MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

private theorem poisson_parity (r : NNReal) :
    (∫ n : ℕ, (-1 : ℝ) ^ n ∂poissonMeasure r) = exp (-2 * (r : ℝ)) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  have h := (NormedSpace.expSeries_div_hasSum_exp (-(r : ℝ))).mul_left (exp (-(r : ℝ)))
  rw [← exp_eq_exp_ℝ, ← exp_add] at h
  convert h.tsum_eq using 1
  · congr with n
    rw [← neg_one_mul (r : ℝ), mul_pow]
    ring
  · congr 1
    ring

private theorem direction_norm {Ω : Type} (N : ℝ → Ω → ℕ) (b : Ω → Bool) (s : ℝ) (ω : Ω) :
    ‖direction N b s ω‖ = 1 := by
  simp only [direction, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  split <;> simp

private theorem direction_measurable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℝ → Ω → ℕ} {b : Ω → Bool} {r : NNReal} (h : PoissonSwitches μ r N b) :
    Measurable (Function.uncurry (direction N b)) := by
  have hp : Measurable (fun n : ℕ => (-1 : ℝ) ^ n) := Measurable.of_discrete
  exact (measurable_const.ite (h.initialMeasurable.comp measurable_snd (measurableSet_singleton true))
    measurable_const).mul (hp.comp h.joint)

private theorem correlation {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℝ → Ω → ℕ} {b : Ω → Bool} {r : NNReal} (h : PoissonSwitches μ r N b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ ω, direction N b s ω * direction N b t ω ∂μ) = exp (-2 * (r : ℝ) * |t - s|) := by
  have ordered {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
      (∫ ω, direction N b u ω * direction N b v ω ∂μ) = exp (-2 * (r : ℝ) * (v - u)) := by
    have hf : Measurable (fun ω ↦ N v ω - N u ω) :=
      (h.joint.comp (measurable_const.prodMk measurable_id)).sub
        (h.joint.comp (measurable_const.prodMk measurable_id))
    calc
      _ = ∫ ω, (-1 : ℝ) ^ (N v ω - N u ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        have hle : N u ω ≤ N v ω := h.monotone ω huv
        have hv : N v ω = N u ω + (N v ω - N u ω) := by omega
        have hsq : ((-1 : ℝ) ^ N u ω) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        simp only [direction]
        rw [hv, pow_add]
        cases hb : b ω <;> simp [← mul_assoc, ← pow_two, hsq]
      _ = ∫ n : ℕ, (-1 : ℝ) ^ n ∂Measure.map (fun ω ↦ N v ω - N u ω) μ :=
        (integral_map hf.aemeasurable (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (-1 : ℝ)^n)).aestronglyMeasurable).symm
      _ = _ := by
        rw [h.poisson u v hu huv, poisson_parity]
        simp [Real.coe_toNNReal _ (sub_nonneg.mpr huv), mul_assoc]
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using ordered hs hst
  · simpa [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub, mul_comm (direction N b t _)] using
      ordered ht hts

private theorem exponential_mass (a s : ℝ) (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ exp (-a * |u - s|)) ∧
    (∫ u : ℝ, exp (-a * |u - s|)) = 2 / a := by
  have left : EqOn (fun u : ℝ ↦ exp (-a * s) * exp (a * u))
      (fun u ↦ exp (-a * |u - s|)) (Iic s) := by
    intro u hu
    dsimp
    rw [abs_of_nonpos (sub_nonpos.mpr (mem_Iic.mp hu)), ← exp_add]
    congr 1
    ring
  have right : EqOn (fun u : ℝ ↦ exp (a * s) * exp (-a * u))
      (fun u ↦ exp (-a * |u - s|)) (Ioi s) := by
    intro u hu
    dsimp
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_Ioi.mp hu).le), ← exp_add]
    congr 1
    ring
  have hl : IntegrableOn (fun u : ℝ ↦ exp (-a * |u - s|)) (Iic s) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic ha s).const_mul (exp (-a * s))) left measurableSet_Iic
  have hr : IntegrableOn (fun u : ℝ ↦ exp (-a * |u - s|)) (Ioi s) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr ha) s).const_mul
      (exp (a * s))) right measurableSet_Ioi
  have hun : Iic s ∪ Ioi s = univ := Iic_union_Ioi
  constructor
  · rw [← integrableOn_univ, ← hun, integrableOn_union]
    exact ⟨hl, hr⟩
  · rw [← setIntegral_univ, ← hun, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hl hr,
      setIntegral_congr_fun measurableSet_Iic left.symm,
      setIntegral_congr_fun measurableSet_Ioi right.symm,
      integral_const_mul, integral_const_mul, integral_exp_mul_Iic ha,
      integral_exp_mul_Ioi (neg_neg_iff_pos.mpr ha)]
    have hh : exp (-a * s) * exp (a * s) = 1 := by rw [← exp_add]; simp
    rw [neg_div_neg_eq, ← mul_div_assoc, ← mul_div_assoc, hh, mul_comm (exp (a * s)), hh]
    ring

private theorem weight_mass (c t : ℝ) (hc : 0 < c) :
    (∫ s in Ioc 0 t, c * exp (-c * (t - s))) ≤ 1 := by
  have heq (s : ℝ) : c * exp (-c * (t - s)) = (c * exp (-c * t)) * exp (c * s) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [heq]
  calc
    _ ≤ ∫ s in Iic t, (c * exp (-c * t)) * exp (c * s) := by
      apply setIntegral_mono_set ((integrableOn_exp_mul_Iic hc t).const_mul _) (ae_of_all _ fun _ => by positivity)
      exact Eventually.of_forall fun _ h ↦ h.2
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Iic hc]
      have hh : exp (-c * t) * exp (c * t) = 1 := by rw [← exp_add]; simp
      rw [← mul_div_assoc, mul_assoc, hh, mul_one, div_self hc.ne']

private theorem second_moment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℝ → Ω → ℕ} {b : Ω → Bool} {r : NNReal}
    (h : PoissonSwitches μ r N b) {c t x₀ : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Integrable (fun ω ↦ (position c x₀ N b t ω - 1 / 2) ^ 2) μ ∧
    (∫ ω, (position c x₀ N b t ω - 1 / 2) ^ 2 ∂μ) ≤
      2 * ((x₀ - 1 / 2) * exp (-c * t)) ^ 2 + c / (r : ℝ) / 2 := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 t)
  let w (s : ℝ) := c * exp (-c * max 0 (t - s))
  let f (s : ℝ) (ω : Ω) := w s * direction N b s ω
  let B := (x₀ - 1 / 2) * exp (-c * t)
  let M (ω : Ω) := ∫ s, f s ω ∂ν
  have hν : ∀ᵐ s ∂ν, s ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hwpos (s : ℝ) : 0 ≤ w s := by dsimp [w]; positivity
  have hwle (s : ℝ) : w s ≤ c := by
    have hx : exp (-c * max 0 (t - s)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (le_max_left _ _))
    exact mul_le_of_le_one_right hc.le hx
  have hwsm : Measurable w := by dsimp [w]; fun_prop
  have hwmass : (∫ s, w s ∂ν) ≤ 1 := by
    refine (integral_congr_ae ?_).le.trans (weight_mass c t hc)
    filter_upwards [hν] with s hs
    simp [w, max_eq_right (sub_nonneg.mpr hs.2)]
  have hMpos (ω : Ω) : position c x₀ N b t ω - 1 / 2 = B + M ω / 2 := by
    have heq : (∫ s in Ioc 0 t, c * exp (-c * (t - s)) * direction N b s ω) = M ω := by
      apply integral_congr_ae
      filter_upwards [hν] with s hs
      simp [w, f, max_eq_right (sub_nonneg.mpr hs.2)]
    unfold position
    rw [heq]
    ring
  have hfsm : Measurable (Function.uncurry f) := (hwsm.comp measurable_fst).mul (direction_measurable h)
  have hfbound (s : ℝ) (ω : Ω) : ‖f s ω‖ ≤ c := by
    rw [show f s ω = w s * direction N b s ω by rfl, norm_mul, direction_norm,
      mul_one, Real.norm_of_nonneg (hwpos s)]
    exact hwle s
  have hMsm : StronglyMeasurable M := hfsm.stronglyMeasurable.integral_prod_left'
  have hMsq : Integrable (fun ω ↦ M ω ^ 2) μ := by
    refine Integrable.of_bound (hMsm.pow 2).aestronglyMeasurable ((c * ν.real univ)^2) ?_
    filter_upwards with ω
    have hMle : ‖M ω‖ ≤ c * ν.real univ := by
      refine norm_integral_le_of_norm_le_const (ae_of_all ν fun s ↦ hfbound s ω)
    rw [norm_pow]
    gcongr
  have hsquare :
      (∫ ω, M ω ^ 2 ∂μ) = ∫ s, ∫ u, ∫ ω, f s ω * f u ω ∂μ ∂ν ∂ν := by
    have hG : Integrable (fun p : (Ω × ℝ) × ℝ ↦ f p.1.2 p.1.1 * f p.2 p.1.1)
        ((μ.prod ν).prod ν) := by
      refine Integrable.of_bound ?_ (c*c) (ae_of_all _ fun p ↦ ?_)
      · exact ((hfsm.comp (measurable_fst.snd.prodMk measurable_fst.fst)).mul
          (hfsm.comp (measurable_snd.prodMk measurable_fst.fst))).aestronglyMeasurable
      · rw [norm_mul]
        gcongr <;> apply hfbound
    calc
      _ = ∫ ω, ∫ s, ∫ u, f s ω * f u ω ∂ν ∂ν ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        simp_rw [integral_const_mul, integral_mul_const, M, pow_two]
      _ = ∫ s, ∫ ω, ∫ u, f s ω * f u ω ∂ν ∂μ ∂ν :=
        integral_integral_swap hG.integral_prod_left
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with s
        apply integral_integral_swap
        refine Integrable.of_bound ?_ (c*c) (ae_of_all _ fun p ↦ ?_)
        · exact ((hfsm.comp (measurable_const.prodMk measurable_fst)).mul
            (hfsm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        · change ‖f s p.1 * f p.2 p.1‖ ≤ c * c
          rw [norm_mul]
          gcongr <;> apply hfbound
  let a : ℝ := 2 * (r : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  let k (s u : ℝ) := exp (-a * |u - s|)
  have hk (s u : ℝ) : 0 ≤ k s u := (exp_pos _).le
  have hkle (s u : ℝ) : k s u ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))
  have hinner (s : ℝ) : (∫ u, w u * k s u ∂ν) ≤ c / (r : ℝ) := by
    obtain ⟨hi, hm⟩ := exponential_mass a s ha
    calc
      _ ≤ ∫ u, c * k s u ∂ν := by
        apply integral_mono (Integrable.of_bound (by dsimp [k]; fun_prop) c ?_)
          ((hi.mono_measure Measure.restrict_le_self).const_mul c)
        · intro u
          exact mul_le_mul_of_nonneg_right (hwle u) (hk s u)
        · filter_upwards with u
          rw [Real.norm_of_nonneg (mul_nonneg (hwpos _) (hk _ _))]
          exact (mul_le_of_le_one_right (hwpos _) (hkle _ _)).trans (hwle _)
      _ ≤ ∫ u, c * k s u := integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun u ↦ mul_nonneg hc.le (hk s u)) (hi.const_mul c)
      _ = _ := by
        change (∫ u, c * exp (-a * |u - s|)) = _
        rw [integral_const_mul, hm]
        dsimp [a]
        field_simp
  have hMmoment : (∫ ω, M ω ^ 2 ∂μ) ≤ c / (r : ℝ) := by
    rw [hsquare]
    have hcorr : (∫ s, ∫ u, ∫ ω, f s ω * f u ω ∂μ ∂ν ∂ν) =
        ∫ s, w s * (∫ u, w u * k s u ∂ν) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hν] with s hs
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hν] with u hu
      have hh (ω : Ω) : f s ω * f u ω =
          (w s * w u) * (direction N b s ω * direction N b u ω) := by dsimp [f]; ring
      simp_rw [hh, integral_const_mul, correlation h hs.1.le hu.1.le, k, a]
      ring
    rw [hcorr]
    calc
      _ ≤ ∫ s, w s * (c / (r : ℝ)) ∂ν := by
        apply integral_mono
        · have hh : Integrable (fun p : ℝ × ℝ ↦ w p.1 * (w p.2 * k p.1 p.2)) (ν.prod ν) := by
            refine Integrable.of_bound (by dsimp [k, w]; fun_prop) (c*c) (ae_of_all _ fun p ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (hwpos _) (mul_nonneg (hwpos _) (hk _ _)))]
            calc
              _ ≤ w p.1 * w p.2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hwpos _) (hkle _ _)) (hwpos _)
              _ ≤ _ := mul_le_mul (hwle _) (hwle _) (hwpos _) hc.le
          simpa only [integral_const_mul] using hh.integral_prod_left
        · exact (Integrable.of_bound hwsm.aestronglyMeasurable c
            (ae_of_all _ fun s ↦ (Real.norm_of_nonneg (hwpos s)).trans_le (hwle s))).mul_const _
        · intro s
          exact mul_le_mul_of_nonneg_left (hinner s) (hwpos s)
      _ ≤ _ := by
        rw [integral_mul_const]
        simpa using mul_le_mul_of_nonneg_right hwmass (by positivity : 0 ≤ c / (r : ℝ))
  have hbound (ω : Ω) : (position c x₀ N b t ω - 1 / 2) ^ 2 ≤ 2 * B^2 + M ω^2 / 2 := by
    rw [hMpos]
    nlinarith [sq_nonneg (B - M ω / 2)]
  have hright : Integrable (fun ω ↦ 2 * B^2 + M ω^2 / 2) μ :=
    (integrable_const _).add (hMsq.div_const _)
  have hleft : Integrable (fun ω ↦ (position c x₀ N b t ω - 1 / 2) ^ 2) μ := by
    apply hright.mono'
    · simp_rw [hMpos, div_eq_mul_inv]
      exact ((stronglyMeasurable_const.add (hMsm.mul stronglyMeasurable_const)).pow _).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound ω
  refine ⟨hleft, (integral_mono hleft hright hbound).trans ?_⟩
  rw [integral_add (integrable_const _) (hMsq.div_const _), integral_const, integral_div]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change 2 * B^2 + (∫ ω, M ω^2 ∂μ) / 2 ≤ 2 * B^2 + c / (r : ℝ) / 2
  gcongr

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_17541.main := by
  intro Ω _ μ _ x₀ _ c rate N initial h hc _ hscale t ht
  obtain ⟨C, hC⟩ := hscale
  have hcRate : Tendsto (fun k ↦ c k / (rate k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun k ↦ C / c k) (Eventually.of_forall fun k ↦ div_nonneg (h k).1.le (by positivity)) ?_ ?_
    · filter_upwards [hC] with k hk
      have hck := (h k).1
      have hrk : 0 < (rate k : ℝ) := (h k).2.1
      apply (le_div_iff₀ hck).mpr
      calc
        _ = (c k)^2 / (rate k : ℝ) := by ring
        _ ≤ _ := hk
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hc).const_mul C
  have hbias : Tendsto (fun k ↦ (x₀ - 1 / 2) * exp (-c k * t)) atTop (𝓝 0) := by
    have hct : Tendsto (fun k ↦ -c k * t) atTop atBot := by
      simpa [neg_mul, mul_comm] using hc.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr ht)
    simpa using (Real.tendsto_exp_atBot.comp hct).const_mul (x₀ - 1 / 2)
  have hlim : Tendsto (fun k ↦ 2 * ((x₀ - 1 / 2) * exp (-c k * t))^2 +
      c k / (rate k : ℝ) / 2) atTop (𝓝 0) := by
    simpa using ((hbias.pow 2).const_mul 2).add (hcRate.div_const 2)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero (g := fun k ↦
    (2 * ((x₀ - 1 / 2) * exp (-c k * t))^2 + c k / (rate k : ℝ) / 2) / ε^2)
    (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) ?_
  · obtain ⟨hi, hb⟩ := second_moment (h k).2.2 (h k).1 (h k).2.1 (t := t) (x₀ := x₀)
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω ↦ sq_nonneg (position (c k) x₀ (N k) (initial k) t ω - 1 / 2)) hi (ε^2)
    have heq : {ω | ε ≤ ‖position (c k) x₀ (N k) (initial k) t ω - 1 / 2‖} =
        {ω | ε^2 ≤ (position (c k) x₀ (N k) (initial k) t ω - 1 / 2)^2} := by
      ext ω
      simp only [mem_ofPred_eq, Real.norm_eq_abs, ← sq_abs (position _ _ _ _ _ _ - 1 / 2)]
      exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
    rw [heq]
    exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa [mul_comm] using hm.trans hb)
  · simpa using hlim.div_const (ε^2)
