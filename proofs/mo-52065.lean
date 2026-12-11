import OMAStatements.S_mo_52065

namespace OMA.S_mo_52065

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal FourierTransform SchwartzMap InnerProductSpace
  Topology ComplexConjugate LinearMap.FiniteRangeSetoid

private noncomputable def bump (c : ℝ) : ContDiffBump c :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private theorem bump_compact (c : ℝ) : HasCompactSupport (fun x : ℝ ↦ ((bump c x : ℝ) : ℂ)) := by
  apply (bump c).hasCompactSupport.mono
  intro x hx
  simpa [mem_support] using hx

private noncomputable def bumpS (c : ℝ) : 𝓢(ℝ, ℂ) :=
  (bump_compact c).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (bump c).contDiff)

private theorem bump_center (c : ℝ) : bumpS c c = 1 := by
  change ((bump c c : ℝ) : ℂ) = 1
  rw [(bump c).one_of_mem_closedBall (Metric.mem_closedBall_self (bump c).rIn_pos.le)]
  simp

private theorem bump_small (c x : ℝ) : ‖bumpS c x‖ ≤ 1 := by
  change ‖((bump c x : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (bump c).nonneg]
  exact (bump c).le_one

private theorem bump_zero {c x : ℝ} (h : 1 / 8 ≤ |x - c|) : bumpS c x = 0 := by
  change ((bump c x : ℝ) : ℂ) = 0
  rw [(bump c).zero_of_le_dist (by simpa [bump, Real.dist_eq] using h)]
  simp

private theorem norm_sq_integral (f : H) : ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hpos : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have h := MemLp.eLpNorm_eq_integral_rpow_norm
    (p := 2) (by norm_num) ENNReal.ofNat_ne_top (Lp.memLp f)
  rw [Lp.norm_def, h]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at *
  rw [ENNReal.toReal_ofReal (by positivity), ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt hpos]

private theorem norm_bumpS (c : ℝ) : ‖(bumpS c).toLp 2 volume‖ ≤ 1 / 2 := by
  let s : Set ℝ := Icc (c - 1 / 8) (c + 1 / 8)
  have hle : ∀ᵐ x : ℝ ∂volume, ‖(bumpS c).toLp 2 volume x‖ ^ 2 ≤ s.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [(bumpS c).coeFn_toLp 2 volume] with x hx
    change (bumpS c).toLp 2 volume x = bumpS c x at hx
    rw [hx]
    by_cases hs : x ∈ s
    · rw [indicator_of_mem hs]
      nlinarith [bump_small c x, norm_nonneg (bumpS c x)]
    · rw [indicator_of_notMem hs, bump_zero]
      · simp
      · by_contra! h
        have ha := abs_lt.mp h
        apply hs
        exact ⟨by linarith, by linarith⟩
  have hI : (∫ x : ℝ, s.indicator (fun _ ↦ (1 : ℝ)) x) = 1 / 4 := by
    rw [integral_indicator measurableSet_Icc, integral_const]
    norm_num [s, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal]
  have hlow := (Lp.memLp ((bumpS c).toLp 2 volume)).integrable_norm_pow (by decide : 2 ≠ 0)
  have htop : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by simp [s, Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have h := integral_mono_ae hlow htop hle
  rw [← norm_sq_integral, hI] at h
  nlinarith [norm_nonneg ((bumpS c).toLp 2 volume)]

private noncomputable def multiplyMeas (a : ℝ → ℂ) (ha : MemLp a ∞ volume) : H →L[ℂ] H :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (ha.toLp a)

private theorem multiplyMeas_ae (a : ℝ → ℂ) (ha : MemLp a ∞ volume) (u : H) :
    multiplyMeas a ha u =ᵐ[volume] fun x ↦ a x * u x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (ha.toLp a) u,
    ha.coeFn_toLp] with x hx ha'
  simpa only [multiplyMeas, ContinuousLinearMap.holderL_apply_apply, ha',
    ContinuousLinearMap.mul_apply'] using hx

private theorem multiply_ae (a : BoundedContinuousFunction ℝ ℂ) (u : H) :
    multiply a u =ᵐ[volume] fun x ↦ a x * u x :=
  multiplyMeas_ae a a.memLp_top u

private noncomputable def timesS (a f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ a f

private theorem timesS_apply (a f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    timesS a f x = a x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth f x

private theorem timesS_one_eq (a f : 𝓢(ℝ, ℂ)) :
    (timesS a f).toLp 1 volume = (ContinuousLinearMap.mul ℂ ℂ).holder 1 (a.toLp 2 volume) (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(timesS a f).coeFn_toLp 1 volume, a.coeFn_toLp 2 volume, f.coeFn_toLp 2 volume,
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) (a.toLp 2 volume) (f.toLp 2 volume)] with x hx ha hf hh
  rw [hx, hh, ha, hf, timesS_apply]
  rfl

private theorem timesS_two_eq (a f : 𝓢(ℝ, ℂ)) :
    (timesS a f).toLp 2 volume = multiply a.toBoundedContinuousFunction (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(timesS a f).coeFn_toLp 2 volume, f.coeFn_toLp 2 volume,
    multiply_ae a.toBoundedContinuousFunction (f.toLp 2 volume)] with x hx hf hh
  rw [hx, hh, hf, timesS_apply]
  rfl

set_option maxHeartbeats 1200000 in
private theorem timesS_bound (a f : 𝓢(ℝ, ℂ)) :
    ‖(timesS a f).toLp 1 volume‖ ≤ ‖a.toLp 2 volume‖ * ‖f.toLp 2 volume‖ := by
  rw [timesS_one_eq]
  have h := ContinuousLinearMap.norm_holder_apply_apply_le (p := 2) (q := 2) (r := 1)
    (μ := (volume : Measure ℝ)) (ContinuousLinearMap.mul ℂ ℂ)
    (a.toLp 2 volume) (f.toLp 2 volume)
  refine h.trans ?_
  calc
    ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖a.toLp 2 volume‖ * ‖f.toLp 2 volume‖ ≤
        1 * ‖a.toLp 2 volume‖ * ‖f.toLp 2 volume‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_mul_le ℂ ℂ
    _ = _ := by rw [one_mul]

private theorem inverse_bound (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖𝓕⁻ f x‖ ≤ ‖f.toLp 1 volume‖ := by
  simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
    using SchwartzMap.norm_fourier_apply_le_toLp_one f (-x)

private noncomputable abbrev F := Lp.fourierTransformₗᵢ ℝ ℂ

private noncomputable def product (a : BoundedContinuousFunction ℝ ℂ) : H →L[ℂ] H :=
  multiply a ∘L F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    multiply a ∘L F.toContinuousLinearEquiv.toContinuousLinearMap

private theorem product_apply (a : BoundedContinuousFunction ℝ ℂ) (u : H) :
    product a u = multiply a (𝓕⁻ (multiply a (𝓕 u))) := rfl

set_option maxHeartbeats 1200000 in
private theorem product_small (a : 𝓢(ℝ, ℂ)) :
    ‖product a.toBoundedContinuousFunction‖ ≤ ‖a.toLp 2 volume‖ * ‖a.toLp 2 volume‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  refine (SchwartzMap.denseRange_toLpCLM
      (E := ℝ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top).induction_on u ?_ ?_
  · exact isClosed_le ((product a.toBoundedContinuousFunction).continuous.norm)
      (continuous_const.mul continuous_norm)
  · intro f
    change ‖product a.toBoundedContinuousFunction (f.toLp 2 volume)‖ ≤
      (‖a.toLp 2 volume‖ * ‖a.toLp 2 volume‖) * ‖f.toLp 2 volume‖
    let y := timesS a (𝓕 f)
    have h₁ : 𝓕 (f.toLp 2 volume) = (𝓕 f).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq f
    have h₂ : multiply a.toBoundedContinuousFunction ((𝓕 f).toLp 2 volume) = y.toLp 2 volume :=
      (timesS_two_eq a (𝓕 f)).symm
    have h₃ : 𝓕⁻ (y.toLp 2 volume) = (𝓕⁻ y).toLp 2 volume :=
      SchwartzMap.toLp_fourierInv_eq y
    have hprod : product a.toBoundedContinuousFunction (f.toLp 2 volume) =
        multiply a.toBoundedContinuousFunction ((𝓕⁻ y).toLp 2 volume) := by
      rw [product_apply, h₁, h₂, h₃]
    rw [hprod]
    have hnorm : ‖multiply a.toBoundedContinuousFunction ((𝓕⁻ y).toLp 2 volume)‖ ≤
        ‖y.toLp 1 volume‖ * ‖a.toLp 2 volume‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [multiply_ae a.toBoundedContinuousFunction ((𝓕⁻ y).toLp 2 volume),
        (𝓕⁻ y).coeFn_toLp 2 volume, a.coeFn_toLp 2 volume] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃, norm_mul]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (inverse_bound y x) (norm_nonneg _))
    refine hnorm.trans ?_
    have hb := timesS_bound a (𝓕 f)
    rw [SchwartzMap.norm_fourier_toL2_eq] at hb
    calc
      ‖y.toLp 1 volume‖ * ‖a.toLp 2 volume‖ ≤ (‖a.toLp 2 volume‖ * ‖f.toLp 2 volume‖) * ‖a.toLp 2 volume‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = _ := by ring

private theorem unit_bump : IsUnit (operator (bumpS 1).toBoundedContinuousFunction) := by
  change IsUnit (1 - product (bumpS 1).toBoundedContinuousFunction)
  apply isUnit_one_sub_of_norm_lt_one
  have h := product_small (bumpS 1)
  have hb := norm_bumpS 1
  nlinarith [norm_nonneg ((bumpS 1).toLp 2 volume)]

private noncomputable abbrev symbol := (bumpS 1).toBoundedContinuousFunction

private theorem clip_one {x : ℝ} (hx : 1 ≤ x) : clip symbol x = 1 := by
  change bumpS 1 (max (-1) (min 1 x)) = 1
  rw [min_eq_left hx, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  exact bump_center 1

private theorem clip_bound (x : ℝ) : ‖clip symbol x‖ ≤ 1 :=
  bump_small 1 _

private noncomputable def phase (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * x * (n : ℝ)) : ℂ) * Complex.I)

private theorem norm_phase (n : ℕ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_smooth (n : ℕ) : ContDiff ℝ (↑(⊤ : ENat)) (phase n) := by
  unfold phase
  have h : ContDiff ℝ (↑(⊤ : ENat)) (fun x : ℝ ↦ -2 * Real.pi * x * (n : ℝ)) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

private noncomputable def freq (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((bump_compact 2).mul_left (f := phase n)).toSchwartzMap
    ((phase_smooth n).mul (bumpS 2).smooth')

private theorem freq_apply (n : ℕ) (x : ℝ) : freq n x = phase n x * bumpS 2 x := rfl

private noncomputable abbrev signal : 𝓢(ℝ, ℂ) := 𝓕⁻ (bumpS 2)

private noncomputable def packet (n : ℕ) : H := 𝓕⁻ ((freq n).toLp 2 volume)

private theorem translate_packet (n : ℕ) (x : ℝ) :
    𝓕⁻ (freq n) x = signal (x - (n : ℝ)) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [freq_apply, phase, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem packet_ae (n : ℕ) : packet n =ᵐ[volume] fun x ↦ signal (x - (n : ℝ)) := by
  rw [packet, SchwartzMap.toLp_fourierInv_eq]
  filter_upwards [(𝓕⁻ (freq n)).coeFn_toLp 2 volume] with x hx
  exact hx.trans (translate_packet n x)

private theorem norm_packet (n : ℕ) : ‖packet n‖ = ‖(bumpS 2).toLp 2 volume‖ := by
  change ‖F.symm ((freq n).toLp 2 volume)‖ = _
  rw [LinearIsometryEquiv.norm_map]
  have h : ∀ᵐ x : ℝ ∂volume, ‖(freq n).toLp 2 volume x‖ = ‖(bumpS 2).toLp 2 volume x‖ := by
    filter_upwards [(freq n).coeFn_toLp 2 volume, (bumpS 2).coeFn_toLp 2 volume] with x hf hg
    rw [hf, hg, freq_apply, norm_mul, norm_phase, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx ↦ hx.ge))

private theorem bump_norm_pos : 0 < ‖(bumpS 2).toLp 2 volume‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hzero : (bumpS 2 : ℝ → ℂ) =ᵐ[volume] (fun _ ↦ 0) :=
    ((bumpS 2).coeFn_toLp 2 volume).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h)
  have he := Measure.eq_of_ae_eq hzero (bumpS 2).continuous continuous_const
  exact one_ne_zero ((bump_center 2).symm.trans (congrFun he 2))

private theorem packet_frequency (n : ℕ) :
    multiply (clip symbol) (𝓕 (packet n)) = 𝓕 (packet n) := by
  rw [packet, FourierInvPair.fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [multiply_ae (clip symbol) ((freq n).toLp 2 volume),
    (freq n).coeFn_toLp 2 volume] with x h₁ h₂
  rw [h₁, h₂]
  by_cases hx : 1 ≤ x
  · rw [clip_one hx, one_mul]
  · rw [freq_apply, bump_zero (by
      rw [abs_of_neg (by linarith : x - 2 < 0)]
      linarith : 1 / 8 ≤ |x - 2|), mul_zero, mul_zero]

private noncomputable def leftCut (s : ℝ) : H →L[ℂ] H :=
  multiplyMeas ((Iic s).indicator (fun _ ↦ (1 : ℂ))) (memLp_top_of_bound
    ((measurable_const.indicator measurableSet_Iic).aestronglyMeasurable) 1
    (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Iic s <;> simp [indicator, hx]))

private theorem leftCut_ae (s : ℝ) (u : H) :
    leftCut s u =ᵐ[volume] (Iic s).indicator u := by
  filter_upwards [multiplyMeas_ae _ _ u] with x hx
  rw [show leftCut s u x = (Iic s).indicator (fun _ ↦ (1 : ℂ)) x * u x from hx]
  by_cases hs : x ∈ Iic s <;> simp [indicator, hs]

private theorem tail_norm_eq (s : ℝ) (n : ℕ) :
    ‖leftCut s (packet n)‖ ^ 2 =
      ∫ x : ℝ, (Iic (s - n)).indicator (fun y ↦ ‖signal y‖ ^ 2) x := by
  rw [norm_sq_integral]
  let g : ℝ → ℝ := (Iic (s - n)).indicator (fun y ↦ ‖signal y‖ ^ 2)
  have hshift : (∫ x : ℝ, g (x + -(n : ℝ))) = ∫ y : ℝ, g y :=
    (measurePreserving_add_right volume (-(n : ℝ))).integral_comp'
      (f := MeasurableEquiv.addRight (-(n : ℝ))) g
  rw [← hshift]
  apply integral_congr_ae
  filter_upwards [leftCut_ae s (packet n), packet_ae n] with x h₁ h₂
  rw [h₁]
  by_cases hx : x ≤ s
  · have hy : x + -(n : ℝ) ≤ s - n := by linarith
    rw [indicator_of_mem (show x ∈ Iic s from hx), h₂, show x - (n : ℝ) = x + -(n : ℝ) from sub_eq_add_neg _ _]
    simp only [g, indicator_of_mem (show x + -(n : ℝ) ∈ Iic (s - n) from hy)]
  · have hy : ¬ x + -(n : ℝ) ≤ s - n := by intro h; apply hx; linarith
    rw [indicator_of_notMem (show x ∉ Iic s from hx), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    simp only [g, indicator_of_notMem (show x + -(n : ℝ) ∉ Iic (s - n) from hy)]

private theorem tail_tends (s : ℝ) :
    Tendsto (fun n : ℕ ↦ leftCut s (packet n)) atTop (𝓝 0) := by
  have hI : Integrable (fun y ↦ ‖signal y‖ ^ 2) volume :=
    (signal.memLp 2 volume).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hlim : Tendsto (fun n : ℕ ↦ ‖leftCut s (packet n)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [tail_norm_eq]
    convert tendsto_integral_of_dominated_convergence (fun y ↦ ‖signal y‖ ^ 2)
      (f := fun _ ↦ (0 : ℝ)) ?_ hI ?_ ?_ using 1
    · simp
    · exact fun n ↦ (hI.indicator measurableSet_Iic).aestronglyMeasurable
    · intro n
      filter_upwards with x
      by_cases hx : x ≤ s - n
      · rw [indicator_of_mem (show x ∈ Iic (s - n) from hx), Real.norm_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem (show x ∉ Iic (s - n) from hx), norm_zero]
        exact sq_nonneg _
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_gt (s - x)
      filter_upwards [eventually_ge_atTop N] with n hn
      symm
      apply indicator_of_notMem
      exact fun (hl : x ≤ s - n) ↦ (not_lt_of_ge (show (N : ℝ) ≤ s - x by
        have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith)) hN
  rw [tendsto_zero_iff_norm_tendsto_zero]
  convert Real.continuous_sqrt.continuousAt.tendsto.comp hlim using 1
  · ext n
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp

private theorem packet_error (n : ℕ) :
    ‖operator (clip symbol) (packet n)‖ ≤ 2 * ‖leftCut 1 (packet n)‖ := by
  have h : operator (clip symbol) (packet n) =
      packet n - multiply (clip symbol) (packet n) := by
    change packet n - product (clip symbol) (packet n) = _
    rw [product_apply, packet_frequency, FourierPair.fourierInv_fourier_eq]
  rw [h]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (packet n) (multiply (clip symbol) (packet n)),
    multiply_ae (clip symbol) (packet n), leftCut_ae 1 (packet n)] with x h₁ h₂ h₃
  rw [h₁]
  change ‖packet n x - multiply (clip symbol) (packet n) x‖ ≤ _
  rw [h₂, h₃]
  by_cases hx : x ≤ 1
  · rw [indicator_of_mem (show x ∈ Iic (1 : ℝ) from hx), ← one_sub_mul, norm_mul]
    have htop : ‖1 - clip symbol x‖ ≤ 2 := by
      calc
        _ ≤ ‖(1 : ℂ)‖ + ‖clip symbol x‖ := norm_sub_le _ _
        _ ≤ ‖(1 : ℂ)‖ + 1 := by linarith [clip_bound x]
        _ = 2 := by norm_num
    exact mul_le_mul_of_nonneg_right htop (norm_nonneg _)
  · rw [clip_one (le_of_lt (lt_of_not_ge hx)), one_mul, sub_self, norm_zero]
    positivity

private theorem no_packet_limit (φ : ℕ → ℕ) (hφ : StrictMono φ) (u : H)
    (hu : Tendsto (packet ∘ φ) atTop (𝓝 u)) : False := by
  have hcut (s : ℕ) : leftCut (s : ℝ) u = 0 :=
    tendsto_nhds_unique ((leftCut (s : ℝ)).continuous.continuousAt.tendsto.comp hu)
      ((tail_tends (s : ℝ)).comp hφ.tendsto_atTop)
  have hae (s : ℕ) : ∀ᵐ x : ℝ ∂volume, x ≤ s → u x = 0 := by
    have hzero := Lp.eq_zero_iff_ae_eq_zero.mp (hcut s)
    filter_upwards [hzero, leftCut_ae (s : ℝ) u] with x h₁ h₂ hx
    rw [indicator_of_mem (show x ∈ Iic (s : ℝ) from hx)] at h₂
    exact h₂.symm.trans h₁
  have hu0 : u = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [ae_all_iff.mpr hae] with x hx
    obtain ⟨s, hs⟩ := exists_nat_gt x
    exact hx s hs.le
  have hconv : Tendsto (fun n ↦ ‖packet (φ n)‖) atTop (𝓝 ‖u‖) := hu.norm
  simp_rw [norm_packet] at hconv
  have hzero := tendsto_nhds_unique hconv tendsto_const_nhds
  rw [hu0, norm_zero] at hzero
  exact (ne_of_gt bump_norm_pos) hzero.symm

private theorem not_fredholm : ¬ (operator (clip symbol)).IsFredholm := by
  let T := operator (clip symbol)
  intro hf
  have hT : Tendsto (fun n ↦ T (packet n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ ↦ norm_nonneg _) packet_error
    simpa using tendsto_const_nhds.mul (tail_tends 1).norm
  obtain ⟨Q, hQ⟩ := ContinuousLinearMap.isFredholm_iff_exists_isQuasiInverse.mp hf
  let V : H →L[ℂ] H := Q ∘L T - 1
  have hfin : V.toLinearMap.HasNoetherianRange :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.mp hQ.1
  let Z := V.toLinearMap.range
  let : IsNoetherian ℂ Z := hfin.isNoetherian_range
  let z (n : ℕ) : Z := ⟨V (packet n), ⟨packet n, rfl⟩⟩
  have hz (n : ℕ) : z n ∈ Metric.closedBall 0 (‖V‖ * ‖(bumpS 2).toLp 2 volume‖) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖V (packet n)‖ ≤ _
    simpa only [norm_packet] using V.le_opNorm (packet n)
  obtain ⟨y, -, φ, hφ, hy⟩ := (isCompact_closedBall _ _).tendsto_subseq hz
  have hy' : Tendsto (fun n ↦ V (packet (φ n))) atTop (𝓝 (y : H)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hy
  have hQ0 := (Q.continuous.continuousAt.tendsto.comp hT).comp hφ.tendsto_atTop
  have hsub (n : ℕ) : Q (T (packet (φ n))) - V (packet (φ n)) = packet (φ n) := by
    simp [V]
  apply no_packet_limit φ hφ (0 - (y : H))
  change Tendsto (fun n ↦ packet (φ n)) atTop (𝓝 (0 - (y : H)))
  simpa only [Function.comp_apply, hsub, map_zero] using hQ0.sub hy'

end OMA.S_mo_52065

open OMA.S_mo_52065

theorem OMA.solution : type_of% @OMA.S_mo_52065.main := by
  refine ⟨symbol, ?_, unit_bump, not_fredholm⟩
  exact bump_compact 1
