import OMAStatements.S_mo_392289
open OMA.S_mo_392289
open MeasureTheory TemperedDistribution FourierTransform Filter Set
open scoped SchwartzMap Topology ENNReal

noncomputable abbrev OmaL2 := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def omaWeight (s x : ℝ) : ℂ := ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ)

lemma oma_weight_growth (s : ℝ) : (omaWeight s).HasTemperateGrowth := by
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (s / 2))

lemma oma_weight_norm (s x : ℝ) :
    ‖omaWeight s x‖ = (1 + ‖x‖ ^ 2) ^ (s / 2) := by
  rw [omaWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma oma_l2_inj : Function.Injective (fun f : OmaL2 => (f : 𝓢'(ℝ, ℂ))) := by
  exact LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

lemma oma_int_pow (f : OmaL2) : Integrable (fun x => ‖f x‖ ^ 2) := by
  simpa using (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)

lemma oma_norm_pow (f : OmaL2) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  calc
    ‖f‖ ^ 2 = Complex.re (inner ℂ f f) := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖f‖ ^ 2 = ((↑‖f‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    _ = ∫ x, ‖f x‖ ^ 2 := by
      rw [L2.inner_def]
      change Complex.reCLM (∫ x, inner ℂ (f x) (f x)) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)]
      apply integral_congr_ae
      filter_upwards with x
      change Complex.re (inner ℂ (f x) (f x)) = _
      rw [inner_self_eq_norm_sq_to_K]
      change ((↑‖f x‖ : ℂ) ^ 2).re = ‖f x‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]

lemma oma_schwartz_pow (f : 𝓢(ℝ, ℂ)) :
    ‖f.toLp 2 volume‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [oma_norm_pow]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  rw [hx]

lemma oma_contraction {s : ℝ} (hs : 0 ≤ s) (g u : OmaL2)
    (hu : besselPotential ℝ ℂ s (g : 𝓢'(ℝ, ℂ)) = (u : 𝓢'(ℝ, ℂ))) :
    ‖g‖ ≤ ‖u‖ := by
  have hw (x : ℝ) : ‖omaWeight (-s) x‖ ≤ 1 := by
    rw [oma_weight_norm]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by linarith)
  have hp : MemLp (omaWeight (-s)) ∞ volume :=
    memLp_top_of_bound (oma_weight_growth (-s)).1.continuous.aestronglyMeasurable 1
      (Eventually.of_forall hw)
  have hd := (besselPotential_neg_apply_eq_iff s (u : 𝓢'(ℝ, ℂ)) (g : 𝓢'(ℝ, ℂ))).2 hu
  rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply] at hd
  change 𝓕⁻ ((TemperedDistribution.smulLeftCLM ℂ (omaWeight (-s))) (𝓕 (u : 𝓢'(ℝ, ℂ)))) = _ at hd
  have he := congrArg (fun z : 𝓢'(ℝ, ℂ) => 𝓕 z) hd
  simp only [fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq] at he
  rw [← Lp.toTemperedDistribution_smul_eq (r := 2) (oma_weight_growth (-s)) hp] at he
  have he' : hp.toLp (omaWeight (-s)) • (𝓕 u) = (𝓕 g : OmaL2) := oma_l2_inj he
  rw [← Lp.norm_fourier_eq g, ← Lp.norm_fourier_eq u, ← he']
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [oma_norm_pow, oma_norm_pow]
  apply integral_mono_ae (oma_int_pow _) (oma_int_pow _)
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hp.toLp (omaWeight (-s))) (𝓕 u), hp.coeFn_toLp] with x hx hy
  rw [hx]
  change ‖(hp.toLp (omaWeight (-s))) x • (𝓕 u : OmaL2) x‖ ^ 2 ≤ _
  rw [hy, norm_smul]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (hw x)

noncomputable def omaWeighted (s : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (omaWeight s) (𝓕 f)

lemma oma_weighted_apply (s : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    omaWeighted s f x = omaWeight s x * (𝓕 f) x := by
  exact congrFun (SchwartzMap.smulLeftCLM_apply (oma_weight_growth s) (𝓕 f)) x

lemma oma_input_norm (s : ℝ) (f : 𝓢(ℝ, ℂ)) (u : OmaL2)
    (hu : besselPotential ℝ ℂ s (f : 𝓢'(ℝ, ℂ)) = (u : 𝓢'(ℝ, ℂ))) :
    ‖u‖ = ‖(omaWeighted s f).toLp 2 volume‖ := by
  rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_apply] at hu
  have he := congrArg (fun z : 𝓢'(ℝ, ℂ) => 𝓕 z) hu
  simp only [fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq] at he
  rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq] at he
  have hh : (omaWeighted s f : 𝓢'(ℝ, ℂ)) = (𝓕 u : OmaL2) := by
    rw [← he]
    ext φ
    simp only [TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.toTemperedDistributionCLM_apply_apply]
    apply integral_congr_ae
    filter_upwards with x
    rw [oma_weighted_apply]
    change φ x • (omaWeight s x * (𝓕 f) x) =
      (SchwartzMap.smulLeftCLM ℂ (omaWeight s) φ) x • (𝓕 f) x
    rw [show (SchwartzMap.smulLeftCLM ℂ (omaWeight s) φ) x = omaWeight s x * φ x from
      congrFun (SchwartzMap.smulLeftCLM_apply (oma_weight_growth s) φ) x]
    simp only [smul_eq_mul]
    ring
  rw [← Lp.toTemperedDistribution_toLp_eq (p := 2)] at hh
  rw [oma_l2_inj hh, Lp.norm_fourier_eq]

noncomputable def omaBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def omaTest : 𝓢(ℝ, ℂ) :=
  (omaBump.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp omaBump.contDiff)

noncomputable def omaDilate (R : ℝ) (hR : 0 < R) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℂ (g := fun x : ℝ => x / R)
    (by
      let L := (ContinuousLinearMap.id ℝ ℝ).smulRight R⁻¹
      have h : (fun x : ℝ => x / R) = ⇑L := by
        funext x
        simp [L, div_eq_mul_inv, smul_eq_mul]
      rw [h]
      exact L.hasTemperateGrowth)
    ⟨1, R, by
      intro x
      rw [pow_one, norm_div, Real.norm_of_nonneg hR.le, mul_add, mul_one]
      have h : R * (‖x‖ / R) = ‖x‖ := by field_simp
      rw [h]
      linarith⟩ f

lemma oma_dilate_apply (R : ℝ) (hR : 0 < R) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    omaDilate R hR f x = f (x / R) := rfl

lemma oma_integral_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 < a) (F : ℝ → E) (hF : Continuous F) :
    (∫ x, F (a * x)) = a⁻¹ • (∫ x, F x) := by
  have hm : Measurable (fun x : ℝ => a * x) := by fun_prop
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable,
    Real.map_volume_mul_left ha.ne', integral_smul_measure, abs_of_pos (inv_pos.mpr ha),
    ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)]

lemma oma_fourier_dilate (R : ℝ) (hR : 0 < R) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕 (omaDilate R hR f)) x = (R : ℂ) * (𝓕 f) (R * x) := by
  have h1 := congrFun (SchwartzMap.fourier_coe (omaDilate R hR f)) x
  have h2 := congrFun (SchwartzMap.fourier_coe f) (R * x)
  rw [h1, h2]
  rw [Real.fourier_eq', Real.fourier_eq']
  let F : ℝ → ℂ := fun t => Complex.exp ((↑(-2 * Real.pi * (t * (R * x))) : ℂ) * Complex.I) * f t
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have he : (fun t : ℝ => Complex.exp ((↑(-2 * Real.pi * @inner ℝ ℝ _ t x) : ℂ) * Complex.I) •
      omaDilate R hR f t) = fun t => F (R⁻¹ * t) := by
    funext t
    rw [oma_dilate_apply]
    simp only [F, Real.inner_apply, smul_eq_mul, div_eq_mul_inv, mul_comm t R⁻¹]
    have hh : t * x = R⁻¹ * t * (R * x) := by field_simp
    rw [hh]
  rw [he, oma_integral_mul _ (inv_pos.mpr hR) F hF, inv_inv, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp [F, mul_comm (R * x) t]

lemma oma_scaled_norm (s R : ℝ) (hs : 0 ≤ s) (hR : 1 ≤ R) (f : 𝓢(ℝ, ℂ)) :
    ‖(omaWeighted s (omaDilate R (by linarith) f)).toLp 2 volume‖ ^ 2 ≤
      R * ‖(omaWeighted s f).toLp 2 volume‖ ^ 2 := by
  have hR' : 0 < R := by linarith
  rw [oma_schwartz_pow, oma_schwartz_pow]
  let F : ℝ → ℝ := fun x => ‖omaWeighted s f x‖ ^ 2
  have hF : Continuous F := (omaWeighted s f).continuous.norm.pow 2
  have hi := oma_integral_mul R hR' F hF
  have he : (∫ x, R ^ 2 * F (R * x)) = R * (∫ x, F x) := by
    rw [integral_const_mul, hi, smul_eq_mul]
    field_simp
  rw [← he]
  apply integral_mono
  · exact ((omaWeighted s (omaDilate R hR' f)).memLp 2 volume).integrable_norm_pow (by norm_num)
  · have hD := ((omaDilate R⁻¹ (inv_pos.mpr hR') (omaWeighted s f)).memLp 2 volume).integrable_norm_pow (by norm_num)
    have hD' : Integrable (fun x => F (R * x)) := by
      simpa only [F, oma_dilate_apply, div_inv_eq_mul, mul_comm] using hD
    exact hD'.const_mul _
  · intro x
    change ‖omaWeighted s (omaDilate R hR' f) x‖ ^ 2 ≤ R ^ 2 * F (R * x)
    rw [oma_weighted_apply, oma_fourier_dilate]
    dsimp [F]
    rw [oma_weighted_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR'.le]
    have hw : ‖omaWeight s x‖ ≤ ‖omaWeight s (R * x)‖ := by
      rw [oma_weight_norm, oma_weight_norm, norm_mul, Real.norm_of_nonneg hR'.le]
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      gcongr
      exact le_mul_of_one_le_left (norm_nonneg _) hR
    calc
      _ ≤ (‖omaWeight s (R * x)‖ * (R * ‖(𝓕 f) (R * x)‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hw (by positivity)) _
      _ = _ := by ring

lemma oma_lower_point (m : ℕ) {R : ℝ} (hR : 1 ≤ R) {x : ℝ}
    (hx : x ∈ Icc (2 * R) (3 * R)) {z : ℂ}
    (hz : Tendsto (tmIntegral m (omaDilate R (by linarith) omaTest) x) (𝓝[>] 0) (𝓝 z)) :
    Real.log R ^ m / 4 ≤ z.re := by
  have hRp : 0 < R := by linarith
  let f := omaDilate R hRp omaTest
  let W := Icc R (4 * R)
  let V := Icc (x - R / 2) (x + R / 2)
  let P : ℝ → ℝ := fun y => omaBump ((x - y) / R) * ((Real.log |y|) ^ m / y)
  have hcoe (y : ℝ) : f (x - y) * pvKernel m y = (P y : ℂ) := by
    change (omaDilate R hRp omaTest) (x - y) * pvKernel m y = _
    rw [oma_dilate_apply]
    change (omaBump ((x - y) / R) : ℂ) * _ = _
    simp [P, pvKernel]
  have hzero (y : ℝ) (hy : y ∉ W) : f (x - y) * pvKernel m y = 0 := by
    rw [hcoe]
    have hdist : 1 ≤ dist ((x - y) / R) 0 := by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hRp, le_div_iff₀ hRp, one_mul]
      rcases lt_or_ge y R with h | h
      · exact le_abs.mpr (Or.inl (by linarith [hx.1]))
      · have : 4 * R < y := lt_of_not_ge (fun hh => hy ⟨h, hh⟩)
        exact le_abs.mpr (Or.inr (by linarith [hx.2]))
    have hh := omaBump.zero_of_le_dist hdist
    simp [P, hh]
  have he (ε : ℝ) (hε : ε < R) : tmIntegral m f x ε =
      ∫ y in W, f (x - y) * pvKernel m y := by
    unfold tmIntegral
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    apply hzero y
    intro hyW
    apply hy
    exact hε.le.trans (hyW.1.trans (le_abs_self y))
  have hW (y : ℝ) (hy : y ∈ W) : 0 < y := hRp.trans_le hy.1
  have hP : ContinuousOn P W := by
    have hc : ContinuousOn (fun y : ℝ => Real.log |y|) W :=
      continuous_abs.continuousOn.log (fun y hy => abs_ne_zero.mpr (hW y hy).ne')
    apply ContinuousOn.mul _ ((hc.pow m).div continuous_id.continuousOn (fun y hy => (hW y hy).ne'))
    exact (omaBump.continuous.comp ((continuous_const.sub continuous_id).div_const R)).continuousOn
  have hi : IntegrableOn P W := hP.integrableOn_compact isCompact_Icc
  have hv : V ⊆ W := by
    intro y hy
    exact ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩
  have hlog (y : ℝ) (hy : y ∈ W) : 0 ≤ Real.log |y| :=
    Real.log_nonneg ((hR.trans hy.1).trans (le_abs_self y))
  have hn (y : ℝ) (hy : y ∈ W) : 0 ≤ P y :=
    mul_nonneg omaBump.nonneg (div_nonneg (pow_nonneg (hlog y hy) _) (hW y hy).le)
  have hk (y : ℝ) (hy : y ∈ V) : Real.log R ^ m / (4 * R) ≤ P y := by
    have hyW := hv hy
    have hb : omaBump ((x - y) / R) = 1 := by
      apply omaBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hRp]
      change |x - y| / R ≤ 1 / 2
      rw [div_le_iff₀ hRp, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have hl := Real.log_le_log hRp (hyW.1.trans (le_abs_self y))
    dsimp [P]
    rw [hb, one_mul]
    exact div_le_div₀ (pow_nonneg (hlog y hyW) _) (pow_le_pow_left₀ (Real.log_nonneg hR) hl _)
      (hW y hyW) hyW.2
  have hlow : Real.log R ^ m / 4 ≤ ∫ y in W, P y := by
    calc
      Real.log R ^ m / 4 = ∫ _ in V, Real.log R ^ m / (4 * R) := by
        rw [setIntegral_const]
        simp only [measureReal_def, V, Real.volume_Icc]
        rw [show x + R / 2 - (x - R / 2) = R by ring, ENNReal.toReal_ofReal hRp.le, smul_eq_mul]
        field_simp
      _ ≤ ∫ y in V, P y := by
        apply setIntegral_mono_on (integrableOn_const (by simp [V])) (hi.mono_set hv)
          measurableSet_Icc
        exact hk
      _ ≤ ∫ y in W, P y := by
        apply setIntegral_mono_set hi
        · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hn)
        · exact Eventually.of_forall hv
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < R :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hRp)
  have hlim : Tendsto (tmIntegral m f x) (𝓝[>] 0)
      (𝓝 (∫ y in W, f (x - y) * pvKernel m y)) :=
    tendsto_congr' (ht.mono he) |>.2 tendsto_const_nhds
  have hEq := tendsto_nhds_unique hz hlim
  rw [hEq]
  have hiC : IntegrableOn (fun y => (P y : ℂ)) W := Complex.ofRealCLM.integrable_comp hi
  simp_rw [hcoe]
  change Real.log R ^ m / 4 ≤ Complex.reCLM (∫ y in W, (P y : ℂ))
  rw [← Complex.reCLM.integral_comp_comm hiC]
  exact hlow

lemma oma_lower_norm (m : ℕ) {R : ℝ} (hR : 1 ≤ R) (g : OmaL2)
    (hg : ∀ᵐ x ∂volume,
      Tendsto (tmIntegral m (omaDilate R (by linarith) omaTest) x) (𝓝[>] 0) (𝓝 (g x))) :
    R * (Real.log R ^ m / 4) ^ 2 ≤ ‖g‖ ^ 2 := by
  let V := Icc (2 * R) (3 * R)
  have h0 : 0 ≤ Real.log R ^ m / 4 := by
    exact div_nonneg (pow_nonneg (Real.log_nonneg hR) _) (by norm_num)
  rw [oma_norm_pow]
  calc
    R * (Real.log R ^ m / 4) ^ 2 = ∫ _ in V, (Real.log R ^ m / 4) ^ 2 := by
      rw [setIntegral_const]
      simp only [measureReal_def, V, Real.volume_Icc, show 3 * R - 2 * R = R by ring,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ R), smul_eq_mul]
    _ ≤ ∫ x in V, ‖g x‖ ^ 2 := by
      have hv : IntegrableOn (fun _ : ℝ => (Real.log R ^ m / 4) ^ 2) V volume :=
        integrableOn_const (by simp [V])
      apply integral_mono_ae hv (oma_int_pow g).integrableOn
      apply (ae_restrict_iff' measurableSet_Icc).2
      filter_upwards [hg] with x hx hxV
      exact sq_le_sq₀ h0 (norm_nonneg _) |>.2
        ((oma_lower_point m hR hxV hx).trans (Complex.re_le_norm _))
    _ ≤ ∫ x, ‖g x‖ ^ 2 :=
      setIntegral_le_integral (oma_int_pow g) (Eventually.of_forall (fun _ => sq_nonneg _))

theorem OMA.solution : type_of% @OMA.S_mo_392289.main := by
  intro m s hm hs
  rintro ⟨C, hC⟩
  let K := ‖(omaWeighted s omaTest).toLp 2 volume‖
  let A := 4 * (|C| * K + 1)
  have hK : 0 ≤ K := norm_nonneg _
  have hCK : 0 ≤ |C| * K := mul_nonneg (abs_nonneg _) hK
  have hA : 1 ≤ A := by dsimp [A]; linarith
  let R := Real.exp A
  have hRp : 0 < R := Real.exp_pos _
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (by linarith)
  obtain ⟨g, u, v, hg, hu, hv, hnorm⟩ := hC (omaDilate R hRp omaTest)
  have h1 := oma_lower_norm m hR g hg
  have h2 := oma_contraction hs.le g u hu
  have h3 := oma_scaled_norm s R hs.le hR omaTest
  have h4 := oma_input_norm s (omaDilate R hRp omaTest) v hv
  rw [← h4] at h3
  have h5 : ‖g‖ ≤ |C| * ‖v‖ :=
    h2.trans (hnorm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
  have h6 : ‖g‖ ^ 2 ≤ (|C| * ‖v‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).2 h5
  rw [mul_pow] at h6
  have h7 : R * (Real.log R ^ m / 4) ^ 2 ≤ R * (|C| * K) ^ 2 := by
    calc
      _ ≤ |C| ^ 2 * ‖v‖ ^ 2 := h1.trans h6
      _ ≤ |C| ^ 2 * (R * K ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = _ := by ring
  have h8 : (Real.log R ^ m / 4) ^ 2 ≤ (|C| * K) ^ 2 := by
    by_contra! h
    exact (not_lt_of_ge h7) (mul_lt_mul_of_pos_left h hRp)
  have h9 := (sq_le_sq₀
    (div_nonneg (pow_nonneg (Real.log_nonneg hR) _) (by norm_num)) hCK).1 h8
  have h10 : A ≤ A ^ m := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one]
    exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hA)
  have hlog : Real.log R = A := Real.log_exp A
  rw [hlog] at h9
  dsimp [A] at h9 h10
  linarith
