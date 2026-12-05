import OMAStatements.S_mo_278928

open MeasureTheory Set Filter Topology
open scoped FourierTransform ContDiff

namespace OMAH

lemma flip_eq (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    ∫ ξ, 𝓕 f ξ • g ξ = ∫ x, f x • 𝓕 g x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg
  convert this using 3
  all_goals first | rfl | skip
  congr 1
  rw [Real.fourier_eq]
  simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply, innerₗ_apply_apply]
  congr 1; ext v; rw [real_inner_comm]

lemma fourier_L2_ae (f : ℝ → ℂ) (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact hcont.locallyIntegrable
  intro g hg hgc
  let φ : SchwartzMap ℝ ℂ := HasCompactSupport.toSchwartzMap (f := fun x => (g x : ℂ))
    (hgc.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg)
  have hφ : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have h1 : ∫ x, g x • ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x
      = Lp.toTemperedDistribution (𝓕 (hf2.toLp f)) φ := by
    rw [Lp.toTemperedDistribution_apply]
    congr 1
  rw [h1, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  have h2 : ∫ x, (𝓕 φ) x • (hf2.toLp f : ℝ → ℂ) x = ∫ x, 𝓕 (φ : ℝ → ℂ) x • f x := by
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  rw [h2, flip_eq _ _ φ.integrable hf1]
  congr 1

lemma ae_bound_of_approx (f : ℝ → ℂ) (hf : MemLp f 2) (fn : ℕ → ℝ → ℂ)
    (h1 : ∀ n, Integrable (fn n)) (h2 : ∀ n, MemLp (fn n) 2)
    (hlim : Tendsto (fun n => eLpNorm (fn n - f) 2 volume) atTop (𝓝 0))
    (M : ℝ) (hM : ∀ n ξ, ‖𝓕 (fn n) ξ‖ ≤ M) :
    ∀ᵐ ξ, ‖((𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ M := by
  have hT : Tendsto (fun n => (h2 n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h2 f hf).2 hlim
  have hF : Tendsto (fun n => (𝓕 ((h2 n).toLp (fn n)) : Lp ℂ 2 (volume : Measure ℝ))) atTop
      (𝓝 (𝓕 (hf.toLp f))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hT ⊢
    refine hT.congr (fun n => ?_)
    have hadd := FourierAdd.fourier_add ((h2 n).toLp (fn n) - hf.toLp f) (hf.toLp f)
    rw [sub_add_cancel] at hadd
    rw [hadd, add_sub_cancel_right, Lp.norm_fourier_eq]
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hF
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => (Lp.aestronglyMeasurable _)) (Lp.aestronglyMeasurable _) hF
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  have hall : ∀ᵐ ξ, ∀ n, ‖((𝓕 ((h2 n).toLp (fn n)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ≤ M := by
    rw [ae_all_iff]
    intro n
    filter_upwards [fourier_L2_ae (fn n) (h1 n) (h2 n)] with ξ hξ
    rw [hξ]; exact hM n ξ
  filter_upwards [hns, hall] with ξ hξ hb
  exact le_of_tendsto hξ.norm (Eventually.of_forall (fun i => hb (ns i)))

lemma tail_lemma (f : ℝ → ℂ) (hf : MemLp f 2) :
    Tendsto (fun n : ℕ => eLpNorm ((Icc (-(n:ℝ)) n).indicator f - f) 2 volume) atTop (𝓝 0) := by
  have hm : ∀ n : ℕ, MemLp ((Icc (-(n:ℝ)) n).indicator f - f) 2 :=
    fun n => (hf.indicator measurableSet_Icc).sub hf
  have heq : ∀ n : ℕ, eLpNorm ((Icc (-(n:ℝ)) n).indicator f - f) 2 volume =
      ENNReal.ofReal ((∫ x, ‖((Icc (-(n:ℝ)) n).indicator f - f) x‖ ^ (2:ℝ)) ^ (2:ℝ)⁻¹) := by
    intro n
    have := (hm n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    simpa using this
  simp_rw [heq]
  have hI : Tendsto (fun n : ℕ => ∫ x, ‖((Icc (-(n:ℝ)) n).indicator f - f) x‖ ^ (2:ℝ)) atTop
      (𝓝 (∫ _x : ℝ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ (2:ℝ))
    · intro n
      exact ((hm n).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
    · simpa using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    · intro n
      refine Eventually.of_forall (fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
      by_cases hx : x ∈ Icc (-(n:ℝ)) n
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · refine Eventually.of_forall (fun x => ?_)
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge |x|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : x ∈ Icc (-(n:ℝ)) n := by
        have : |x| ≤ n := hN.trans (by exact_mod_cast hn)
        rw [abs_le] at this; exact this
      simp [Set.indicator_of_mem hx]
  simp only [integral_zero] at hI
  have hc : Tendsto (fun y : ℝ => ENNReal.ofReal (y ^ (2:ℝ)⁻¹)) (𝓝 0) (𝓝 (ENNReal.ofReal ((0:ℝ) ^ (2:ℝ)⁻¹))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))).tendsto)
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at hc
  exact hc.comp hI

lemma ibp (a L R : ℝ) (ha : a ≠ 0) (hL : 0 < L) (hLR : L ≤ R) :
    ‖∫ v in L..R, Complex.exp (↑(a*v) * Complex.I) * ((v⁻¹ : ℝ) : ℂ)‖ ≤ 3 / (|a| * L) := by
  set E : ℝ → ℂ := fun v => Complex.exp (↑(a*v) * Complex.I) with hE
  set c : ℂ := 1 / (↑a * Complex.I) with hc
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  have hc1 : c * (↑a * Complex.I) = 1 := by
    rw [hc]; field_simp
  have hcn : ‖c‖ = 1/|a| := by
    rw [hc, norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hEn : ∀ v, ‖E v‖ = 1 := by
    intro v; rw [hE]; exact Complex.norm_exp_ofReal_mul_I _
  have hEd : ∀ v, HasDerivAt E (E v * (↑a * Complex.I)) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => ((a * v : ℝ) : ℂ) * Complex.I) (↑a * Complex.I) v := by
      have := ((hasDerivAt_id v).const_mul a).ofReal_comp.mul_const Complex.I
      simpa using this
    exact h1.cexp
  have hpos : ∀ v ∈ Set.uIcc L R, 0 < v := by
    intro v hv; rw [Set.uIcc_of_le hLR] at hv; exact lt_of_lt_of_le hL hv.1
  set G : ℝ → ℂ := fun v => c * (E v * ((v⁻¹ : ℝ) : ℂ)) with hG
  set G' : ℝ → ℂ := fun v => E v * ((v⁻¹ : ℝ) : ℂ) - c * (E v * (((v^2)⁻¹ : ℝ) : ℂ)) with hG'
  have hGd : ∀ v ∈ Set.uIcc L R, HasDerivAt G (G' v) v := by
    intro v hv
    have hv0 : v ≠ 0 := (hpos v hv).ne'
    have hi : HasDerivAt (fun v : ℝ => ((v⁻¹ : ℝ) : ℂ)) ((-(v^2)⁻¹ : ℝ) : ℂ) v :=
      (hasDerivAt_inv hv0).ofReal_comp
    refine (((hEd v).mul hi).const_mul c).congr_deriv ?_
    have h3 : c * (E v * (↑a * Complex.I) * ((v⁻¹:ℝ):ℂ)) = E v * ((v⁻¹:ℝ):ℂ) := by
      rw [show c * (E v * (↑a * Complex.I) * ((v⁻¹:ℝ):ℂ)) =
        (c * (↑a * Complex.I)) * (E v * ((v⁻¹:ℝ):ℂ)) by ring, hc1, one_mul]
    rw [mul_add, h3, hG']; push_cast; ring
  have hcont2 : ContinuousOn (fun v : ℝ => c * (E v * (((v^2)⁻¹ : ℝ) : ℂ))) (Set.uIcc L R) := by
    intro v hv
    have hv0 : v ≠ 0 := (hpos v hv).ne'
    apply ContinuousAt.continuousWithinAt
    simp only [hE]
    fun_prop (disch := simp [hv0])
  have hcont1 : ContinuousOn G' (Set.uIcc L R) := by
    intro v hv
    have hv0 : v ≠ 0 := (hpos v hv).ne'
    apply ContinuousAt.continuousWithinAt
    simp only [hG', hE]
    fun_prop (disch := simp [hv0])
  have hint1 : IntervalIntegrable G' volume L R := hcont1.intervalIntegrable
  have hint2 := hcont2.intervalIntegrable (μ := volume)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hint1
  have key : ∫ v in L..R, E v * ((v⁻¹ : ℝ) : ℂ) =
      (G R - G L) + ∫ v in L..R, c * (E v * (((v^2)⁻¹ : ℝ) : ℂ)) := by
    rw [← hFTC, ← intervalIntegral.integral_add hint1 hint2]
    congr 1; ext v; simp only [hG']; ring
  have hGn : ∀ v, L ≤ v → ‖G v‖ ≤ 1 / (|a| * L) := by
    intro v hv
    have hv0 : 0 < v := lt_of_lt_of_le hL hv
    rw [hG]; simp only
    rw [norm_mul, norm_mul, hEn, hcn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hv0)]
    have : v⁻¹ ≤ L⁻¹ := inv_anti₀ hL hv
    have ha0 : 0 < |a| := abs_pos.2 ha
    rw [one_mul, one_div_mul_eq_div, div_le_div_iff₀ ha0 (by positivity)]
    calc v⁻¹ * (|a| * L) = |a| * (v⁻¹ * L) := by ring
      _ ≤ |a| * (L⁻¹ * L) := by gcongr
      _ = 1 * |a| := by rw [inv_mul_cancel₀ hL.ne']; ring
  have hsq : ∫ v in L..R, (1/|a|) * (v^2)⁻¹ = (1/|a|) * (L⁻¹ - R⁻¹) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hd : ∀ v ∈ Set.uIcc L R, HasDerivAt (fun v : ℝ => -v⁻¹) ((v^2)⁻¹) v := by
      intro v hv
      have := (hasDerivAt_inv (hpos v hv).ne').fun_neg
      simpa using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · ring
    · apply ContinuousOn.intervalIntegrable
      intro v hv
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := simp [(hpos v hv).ne'])
  have hbound2 : ‖∫ v in L..R, c * (E v * (((v^2)⁻¹ : ℝ) : ℂ))‖ ≤ 1 / (|a| * L) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hLR
      (μ := volume) (f := fun v => c * (E v * (((v^2)⁻¹ : ℝ) : ℂ))) (g := fun v => (1/|a|) * (v^2)⁻¹) ?_ ?_
    · rw [hsq] at h
      refine h.trans ?_
      have : 0 ≤ R⁻¹ := inv_nonneg.2 (hL.le.trans hLR)
      rw [one_div_mul_eq_div, div_le_div_iff₀ (abs_pos.2 ha) (by positivity)]
      have : 0 ≤ |a| := abs_nonneg a
      nlinarith [inv_mul_cancel₀ hL.ne', mul_nonneg this (mul_nonneg hL.le ‹0 ≤ R⁻¹›)]
    · refine Eventually.of_forall (fun v hv => ?_)
      rw [norm_mul, norm_mul, hEn, hcn, Complex.norm_real, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (v^2)⁻¹)]
    · apply ContinuousOn.intervalIntegrable
      intro v hv
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := simp [(hpos v hv).ne'])
  show ‖∫ v in L..R, E v * ((v⁻¹ : ℝ) : ℂ)‖ ≤ 3 / (|a| * L)
  rw [key]
  calc ‖(G R - G L) + ∫ v in L..R, c * (E v * (((v^2)⁻¹ : ℝ) : ℂ))‖
      ≤ ‖G R‖ + ‖G L‖ + 1 / (|a| * L) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _)) hbound2)
    _ ≤ 1 / (|a| * L) + 1 / (|a| * L) + 1 / (|a| * L) := by
        gcongr
        · exact hGn R hLR
        · exact hGn L le_rfl
    _ = 3 / (|a| * L) := by ring

lemma ii (a L R : ℝ) (hL : 0 < L) (hLR : L ≤ R) :
    IntervalIntegrable (fun v : ℝ => Complex.exp (↑(a*v) * Complex.I) * ((v⁻¹ : ℝ) : ℂ))
      volume L R := by
  apply ContinuousOn.intervalIntegrable
  intro v hv
  rw [Set.uIcc_of_le hLR] at hv
  have hv0 : v ≠ 0 := (lt_of_lt_of_le hL hv.1).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := simp [hv0])

lemma far (a L R : ℝ) (ha : a ≠ 0) (hL : 0 < L) (hLR : L ≤ R) :
    ‖∫ v in L..R, (Complex.exp (↑(a*v) * Complex.I) - Complex.exp (↑(-a*v) * Complex.I))
        * ((v⁻¹ : ℝ) : ℂ)‖ ≤ 6 / (|a| * L) := by
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (ii a L R hL hLR) (ii (-a) L R hL hLR)]
  have h1 := ibp a L R ha hL hLR
  have h2 := ibp (-a) L R (neg_ne_zero.2 ha) hL hLR
  rw [abs_neg] at h2
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 3 / (|a| * L) + 3 / (|a| * L) := add_le_add h1 h2
    _ = 6 / (|a| * L) := by ring

lemma near (a M : ℝ) (hM : 1 ≤ M) :
    ‖∫ v in (1:ℝ)..M, (Complex.exp (↑(a*v) * Complex.I) - Complex.exp (↑(-a*v) * Complex.I))
        * ((v⁻¹ : ℝ) : ℂ)‖ ≤ 2 * |a| * (M - 1) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := M) (C := 2 * |a|)
    (f := fun v : ℝ => (Complex.exp (↑(a*v) * Complex.I) - Complex.exp (↑(-a*v) * Complex.I))
        * ((v⁻¹ : ℝ) : ℂ)) ?_
  · rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ M - 1)] at h
  intro v hv
  rw [Set.uIoc_of_le hM] at hv
  have hv0 : 0 < v := by linarith [hv.1]
  have hx : ∀ x : ℝ, ‖Complex.exp (↑x * Complex.I) - 1‖ ≤ |x| := by
    intro x
    rw [mul_comm]
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
  have hdiff : ‖Complex.exp (↑(a*v) * Complex.I) - Complex.exp (↑(-a*v) * Complex.I)‖
      ≤ 2 * |a| * v := by
    calc _ = ‖(Complex.exp (↑(a*v) * Complex.I) - 1) - (Complex.exp (↑(-a*v) * Complex.I) - 1)‖ := by
          ring_nf
      _ ≤ |a*v| + |-a*v| := (norm_sub_le _ _).trans (add_le_add (hx _) (hx _))
      _ = 2 * |a| * v := by
          rw [neg_mul, abs_neg, abs_mul, abs_of_pos hv0]; ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv0)]
  calc _ ≤ 2 * |a| * v * v⁻¹ := by gcongr
    _ = 2 * |a| := by field_simp

lemma K_bound (a R : ℝ) (hR : 1 ≤ R) :
    ‖∫ v in (1:ℝ)..R, (Complex.exp (↑(a*v) * Complex.I) - Complex.exp (↑(-a*v) * Complex.I))
        * ((v⁻¹ : ℝ) : ℂ)‖ ≤ 8 := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha0 : 0 < |a| := abs_pos.2 ha
  by_cases h1 : |a| * R ≤ 1
  · refine (near a R hR).trans ?_
    nlinarith
  by_cases h2 : 1 ≤ |a|
  · refine (far a 1 R ha one_pos hR).trans ?_
    rw [mul_one, div_le_iff₀ ha0]; linarith
  push Not at h1 h2
  set L := 1 / |a| with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, le_div_iff₀ ha0]; linarith
  have hLR : L ≤ R := by rw [hLdef, div_le_iff₀ ha0]; linarith
  have haL : |a| * L = 1 := by rw [hLdef]; field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := L)]
  · refine (norm_add_le _ _).trans ?_
    have e1 := near a L hL1
    have e2 := far a L R ha (by linarith) hLR
    rw [haL] at e2
    have : 2 * |a| * (L - 1) ≤ 2 := by nlinarith
    linarith
  · simp_rw [sub_mul]
    exact (ii a 1 L one_pos hL1).sub (ii (-a) 1 L one_pos hL1)
  · simp_rw [sub_mul]
    exact (ii a L R (by linarith) hLR).sub (ii (-a) L R (by linarith) hLR)

lemma trunc_bound (b : ℝ → ℂ) (hbc : Continuous b) (K : ℝ) (hK : ∀ s, ‖b s‖ ≤ K)
    (hout : ∀ s, 1 ≤ |s| → b s = ((s⁻¹ : ℝ) : ℂ)) (R : ℝ) (hR : 1 ≤ R) (ξ : ℝ) :
    ‖𝓕 ((Icc (-R) R).indicator b) ξ‖ ≤ 2 * K + 8 := by
  set a : ℝ := -2 * Real.pi * ξ with ha
  set f : ℝ → ℂ := fun v => Complex.exp (↑(a*v) * Complex.I) * b v with hf
  have hfc : Continuous f := by
    rw [hf]; exact (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(a*v) * Complex.I)).mul hbc
  have h1 : 𝓕 ((Icc (-R) R).indicator b) ξ = ∫ v in (-R)..R, f v := by
    rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1; ext v
    by_cases hv : v ∈ Icc (-R) R
    · simp only [Set.indicator_of_mem hv, hf, smul_eq_mul]
      congr 3; rw [ha]; push_cast; ring
    · simp [Set.indicator_of_notMem hv]
  have hii : ∀ x y : ℝ, IntervalIntegrable f volume x y := fun x y => hfc.intervalIntegrable x y
  have h2 : ∫ v in (-R)..R, f v = (∫ v in (-R)..(-1), f v) + (∫ v in (-1:ℝ)..1, f v)
      + ∫ v in (1:ℝ)..R, f v := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  have h3 : (∫ v in (-R)..(-1), f v) + ∫ v in (1:ℝ)..R, f v =
      ∫ v in (1:ℝ)..R, (Complex.exp (↑(a*v) * Complex.I) - Complex.exp (↑(-a*v) * Complex.I))
        * ((v⁻¹ : ℝ) : ℂ) := by
    have e := intervalIntegral.integral_comp_neg (a := (1:ℝ)) (b := R) f
    have hn : IntervalIntegrable (fun x => f (-x)) volume 1 R :=
      (hfc.comp continuous_neg).intervalIntegrable _ _
    rw [← e, ← intervalIntegral.integral_add hn (hii _ _)]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hR] at hv
    have hv1 : 1 ≤ v := hv.1
    simp only [hf]
    rw [hout v (by rw [abs_of_pos (by linarith)]; exact hv1),
      hout (-v) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hv1)]
    push_cast
    ring_nf
  have h4 : ‖∫ v in (-1:ℝ)..1, f v‖ ≤ 2 * K := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1:ℝ)) (b := 1) (C := K)
      (f := f) (fun v _ => by
        rw [hf]; simp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hK v)
    norm_num at this; linarith
  rw [h1, h2, add_right_comm, h3]
  calc _ ≤ ‖∫ v in (1:ℝ)..R, (Complex.exp (↑(a*v) * Complex.I) - Complex.exp (↑(-a*v) * Complex.I))
        * ((v⁻¹ : ℝ) : ℂ)‖ + ‖∫ v in (-1:ℝ)..1, f v‖ := norm_add_le _ _
    _ ≤ 8 + 2 * K := add_le_add (K_bound a R hR) h4
    _ = 2 * K + 8 := by ring

lemma b_cont (β : ℝ → ℝ) (hc : Continuous β) (δ : ℝ) (hδ : 0 < δ)
    (h1 : ∀ s : ℝ, |s| < δ → β s = 1) :
    Continuous (OMA.S_mo_278928.cutoffReciprocal β) := by
  rw [continuous_iff_continuousAt]
  intro s
  unfold OMA.S_mo_278928.cutoffReciprocal
  by_cases hs : s = 0
  · subst hs
    apply continuousAt_const.congr (f := fun _ => (0:ℂ))
    have : Metric.ball (0:ℝ) δ ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds 0 hδ
    filter_upwards [this] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simp [h1 t ht]
  · exact Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.sub hc.continuousAt).div continuousAt_id hs)

lemma b_out (β : ℝ → ℝ) (hc : Continuous β) (hs : ∀ s ∉ Icc (-1 : ℝ) 1, β s = 0) :
    ∀ s, 1 ≤ |s| → OMA.S_mo_278928.cutoffReciprocal β s = ((s⁻¹ : ℝ) : ℂ) := by
  have hcl : IsClosed {s : ℝ | β s = 0} := isClosed_eq hc continuous_const
  have hR : Ici (1:ℝ) ⊆ {s : ℝ | β s = 0} := by
    rw [← closure_Ioi]
    apply hcl.closure_subset_iff.2
    intro s hs'
    exact hs s (fun h => by have := h.2; simp at hs'; linarith)
  have hL : Iic (-1:ℝ) ⊆ {s : ℝ | β s = 0} := by
    rw [← closure_Iio]
    apply hcl.closure_subset_iff.2
    intro s hs'
    exact hs s (fun h => by have := h.1; simp at hs'; linarith)
  intro s h
  have hb : β s = 0 := by
    rcases le_abs'.1 h with h' | h'
    · exact hL (show s ∈ Iic (-1) from h')
    · exact hR (show s ∈ Ici 1 from h')
  unfold OMA.S_mo_278928.cutoffReciprocal
  rw [hb]; simp

end OMAH

open OMAH in
theorem OMA.solution : type_of% @OMA.S_mo_278928.main := by
  intro β hβ hsupp hδ
  obtain ⟨δ, hδ0, hδ1⟩ := hδ
  have hc : Continuous β := hβ.continuous
  set b := OMA.S_mo_278928.cutoffReciprocal β with hbdef
  have hbc : Continuous b := b_cont β hc δ hδ0 hδ1
  have hout : ∀ s, 1 ≤ |s| → b s = ((s⁻¹ : ℝ) : ℂ) := b_out β hc hsupp
  obtain ⟨K0, hK0⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hbc.continuousOn
  set K := max K0 1 with hKdef
  have hK : ∀ s, ‖b s‖ ≤ K := by
    intro s
    by_cases h : s ∈ Icc (-1:ℝ) 1
    · exact (hK0 s h).trans (le_max_left _ _)
    · have h' : 1 ≤ |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hout s h', Complex.norm_real, Real.norm_eq_abs, abs_inv]
      exact (inv_le_one_of_one_le₀ h').trans (le_max_right _ _)
  have hK1 : 1 ≤ K := le_max_right _ _
  have hb : MemLp b 2 := by
    rw [memLp_two_iff_integrable_sq_norm hbc.aestronglyMeasurable]
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (K^2 + 1)))
      (hbc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall (fun s => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpos : 0 < 1 + s^2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    by_cases h : 1 ≤ |s|
    · rw [hout s h, Complex.norm_real, Real.norm_eq_abs, abs_inv, inv_pow, sq_abs]
      have hs2 : 1 ≤ s^2 := by nlinarith [sq_abs s, abs_nonneg s]
      have hs0 : 0 < s^2 := by linarith
      rw [inv_mul_eq_div, div_le_iff₀ hs0]
      nlinarith [sq_nonneg K]
    · push Not at h
      have hs2 : s^2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
      have := hK s
      have h0 : 0 ≤ ‖b s‖ := norm_nonneg _
      have : ‖b s‖^2 ≤ K^2 := by nlinarith
      nlinarith [sq_nonneg s, sq_nonneg (‖b s‖)]
  set fn : ℕ → ℝ → ℂ := fun n => (Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)).indicator b with hfn
  have hfn1 : ∀ n, Integrable (fn n) := fun n =>
    (hbc.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hfn2 : ∀ n, MemLp (fn n) 2 := fun n => hb.indicator measurableSet_Icc
  have hlim : Tendsto (fun n => eLpNorm (fn n - b) 2 volume) atTop (𝓝 0) :=
    (tail_lemma b hb).comp (tendsto_add_atTop_nat 1)
  have hM : ∀ n ξ, ‖𝓕 (fn n) ξ‖ ≤ 2 * K + 8 := fun n ξ =>
    trunc_bound b hbc K hK hout _ (by exact_mod_cast Nat.le_add_left 1 n) ξ
  have hae := ae_bound_of_approx b hb fn hfn1 hfn2 hlim (2 * K + 8) hM
  set F : ℝ → ℂ := ((𝓕 (hb.toLp b) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) with hF
  set M := 2 * K + 8 with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; linarith
  refine ⟨hb, fun ξ => if ‖F ξ‖ ≤ M then F ξ else 0, 2 * M, ?_, 1, one_pos, ?_⟩
  · filter_upwards [hae] with ξ h
    show F ξ = _
    simp only [if_pos h]
  · intro T _ τ
    have hg : ∀ x, ‖(if ‖F x‖ ≤ M then F x else 0)‖ ≤ M := by
      intro x; split_ifs with h
      · exact h
      · simpa using hM0
    refine (norm_sub_le _ _).trans ?_
    linarith [hg (T * (τ - 1 / 2) / (2 * Real.pi)), hg (T * (τ + 1 / 2) / (2 * Real.pi))]

