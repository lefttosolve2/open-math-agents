import OMAStatements.S_mo_265287

open scoped BigOperators ZMod ComplexConjugate MeasureTheory

namespace OMA.S_mo_265287

/-- Even the closed Shannon passband of radius (1/N) contains only the
specified lattice frequency at its reciprocal signed scale. -/
theorem closed_centered_integer_selection {N : ℕ} [NeZero N]
    (k : ZMod N) (q : ℤ) (hk : k ≠ 0) :
    |(k.valMinAbs : ℝ)⁻¹ * (q : ℝ) - 1| ≤ (N : ℝ)⁻¹ → q = k.valMinAbs := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hkZ : k.valMinAbs ≠ 0 := fun h => hk ((ZMod.valMinAbs_eq_zero k).mp h)
  have hkR : (k.valMinAbs : ℝ) ≠ 0 := by exact_mod_cast hkZ
  intro hsmall
  rw [inv_mul_eq_div, div_sub_one hkR, abs_div] at hsmall
  have hdist := (div_le_iff₀ (abs_pos.mpr hkR)).mp hsmall
  have hbound : |(k.valMinAbs : ℝ)| < (N : ℝ) := by
    have h := ZMod.valMinAbs_mem_Ioc k
    have hlow : -(N : ℝ) < (k.valMinAbs : ℝ) * 2 := by exact_mod_cast h.1
    have hhigh : (k.valMinAbs : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast h.2
    exact abs_lt.mpr ⟨by linarith only [hN, hlow], by linarith only [hN, hhigh]⟩
  have hscale : (N : ℝ)⁻¹ * |(k.valMinAbs : ℝ)| < 1 := by
    rw [inv_mul_eq_div]
    exact (div_lt_iff₀ hN).mpr (by simpa using hbound)
  obtain ⟨hneg, hpos⟩ := abs_lt.mp (hdist.trans_lt hscale)
  have hnZ : (-1 : ℤ) < q - k.valMinAbs := by exact_mod_cast hneg
  have hpZ : q - k.valMinAbs < (1 : ℤ) := by exact_mod_cast hpos
  omega

/-- The open spectral window singles out the targeted Fourier coefficient. -/
theorem centered_integer_selection {N : ℕ} [NeZero N]
    (k : ZMod N) (q : ℤ) (hk : k ≠ 0) :
    |(k.valMinAbs : ℝ)⁻¹ * (q : ℝ) - 1| < (N : ℝ)⁻¹ ↔ q = k.valMinAbs := by
  constructor
  · intro h
    exact closed_centered_integer_selection k q hk h.le
  · intro hq
    subst q
    have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hkZ : k.valMinAbs ≠ 0 := fun h => hk ((ZMod.valMinAbs_eq_zero k).mp h)
    have hkR : (k.valMinAbs : ℝ) ≠ 0 := by exact_mod_cast hkZ
    simp [hkR, inv_pos.mpr hN]

theorem centered_frequency_selection {N : ℕ} [NeZero N]
    (k j : ZMod N) (hk : k ≠ 0) :
    |(k.valMinAbs : ℝ)⁻¹ * (j.valMinAbs : ℝ) - 1| < (N : ℝ)⁻¹ ↔ j = k :=
  (centered_integer_selection k j.valMinAbs hk).trans ZMod.valMinAbs_inj

/-- No discrete frequency meets the endpoints at a witnessing scale. -/
theorem centered_integer_avoids_cutoff {N : ℕ} [NeZero N]
    (k : ZMod N) (q : ℤ) (hk : k ≠ 0) :
    |(k.valMinAbs : ℝ)⁻¹ * (q : ℝ) - 1| ≠ (N : ℝ)⁻¹ := by
  intro heq
  have h := closed_centered_integer_selection k q hk heq.le
  exact ((centered_integer_selection k q hk).mpr h).ne heq



section ConvolutionBridge

open scoped ZMod ComplexConjugate

private theorem wavelet_char_conj {N : ℕ} [NeZero N] (k : ZMod N) :
    conj (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- The inverse DFT multiplier is the cyclic convolution with the corresponding kernel. -/
theorem wavelet_multiplier_eq_cyclicConvolution {N : ℕ} [NeZero N]
    (m x : ZMod N → ℂ) (t : ZMod N) :
    𝓕⁻ (fun k => m k * 𝓕 x k) t =
      ∑ j : ZMod N, x j * 𝓕⁻ m (t - j) := by
  simp only [ZMod.invDFT_apply, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have h : ZMod.stdAddChar (k * (t - j)) =
      ZMod.stdAddChar (k * t) * ZMod.stdAddChar (-(j * k)) := by
    rw [mul_sub, mul_comm k j, sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [h]
  ring

/-- A real frequency multiplier has a conjugate-symmetric spatial kernel. -/
theorem wavelet_real_multiplier_conj {N : ℕ} [NeZero N] (m : ZMod N → ℂ)
    (hm : ∀ k, conj (m k) = m k) (t : ZMod N) :
    conj (𝓕⁻ m t) = 𝓕⁻ m (-t) := by
  simp only [ZMod.invDFT_apply, smul_eq_mul, map_mul, map_inv₀, Complex.conj_natCast,
    map_sum, wavelet_char_conj, hm, mul_neg]

/-- A real frequency multiplier gives the usual translated wavelet correlation. -/
theorem wavelet_multiplier_eq_cyclicCorrelation {N : ℕ} [NeZero N]
    (m x : ZMod N → ℂ) (hm : ∀ k, conj (m k) = m k) (t : ZMod N) :
    𝓕⁻ (fun k => m k * 𝓕 x k) t =
      ∑ j : ZMod N, x j * conj (𝓕⁻ m (j - t)) := by
  rw [wavelet_multiplier_eq_cyclicConvolution]
  simp only [wavelet_real_multiplier_conj m hm, neg_sub]

theorem wavelet_periodicKernel_periodic {N : ℕ} [NeZero N] (m : ZMod N → ℂ) :
    Function.Periodic (waveletPeriodicKernel m) (N : ℝ) := by
  intro r
  unfold waveletPeriodicKernel
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (fun v : ℂ => v * m k)
  rw [Complex.ofReal_add, Complex.ofReal_natCast]
  let z : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k.valMinAbs : ℂ) * (r : ℂ) / N
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have he : 2 * (Real.pi : ℂ) * Complex.I * (k.valMinAbs : ℂ) * ((r : ℂ) + N) / N =
      z + (k.valMinAbs : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp [z]
    rw [mul_add, add_div, mul_div_cancel_right₀ _ hN]
    ring
  rw [he]
  exact (Complex.exp_periodic.int_mul k.valMinAbs) z

/-- Sampling the finite Fourier-series kernel gives the inverse discrete Fourier transform. -/
theorem wavelet_periodicKernel_sample {N : ℕ} [NeZero N]
    (m : ZMod N → ℂ) (t : ℤ) :
    waveletPeriodicKernel m (t : ℝ) = 𝓕⁻ m (t : ZMod N) := by
  simp only [waveletPeriodicKernel, ZMod.invDFT_apply, smul_eq_mul, Complex.ofReal_intCast]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have h : ((k.valMinAbs * t : ℤ) : ZMod N) = k * t := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs]
  rw [← h, ZMod.stdAddChar_coe, Int.cast_mul]
  congr 2
  ring

end ConvolutionBridge

open MeasureTheory

private theorem motherResponse_support (N : ℕ) (frequency : ℝ) :
    |frequency - 1| < (N : ℝ)⁻¹ ↔
      frequency ∈ Set.Ioo (1 - (N : ℝ)⁻¹) (1 + (N : ℝ)⁻¹) := by
  rw [abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨hleft, hright⟩ <;> constructor <;> linarith

private theorem motherResponse_memLp (N : ℕ) :
    MemLp (fun frequency : ℝ => (motherResponse N frequency : ℂ)) 2 volume := by
  let passband := Set.Ioo (1 - (N : ℝ)⁻¹) (1 + (N : ℝ)⁻¹)
  have hresponse : (fun frequency => (motherResponse N frequency : ℂ)) =
      passband.indicator (fun _ => (1 : ℂ)) := by
    funext frequency
    by_cases hfrequency : frequency ∈ passband
    · have hband := (motherResponse_support N frequency).2 hfrequency
      simp [motherResponse, hband, hfrequency]
    · have hnoband : ¬ |frequency - 1| < (N : ℝ)⁻¹ :=
        fun h => hfrequency ((motherResponse_support N frequency).1 h)
      simp [motherResponse, hnoband, hfrequency]
  rw [hresponse]
  refine memLp_indicator_const 2 measurableSet_Ioo 1 (Or.inr ?_)
  exact Real.volume_Ioo.trans_ne ENNReal.ofReal_ne_top

private theorem motherResponse_calderon (N : ℕ) (hN : 2 ≤ N) :
    Integrable (fun frequency : ℝ => (motherResponse N frequency)^2 / |frequency|) ∧
      (∫ frequency : ℝ, (motherResponse N frequency)^2 / |frequency|) =
        Real.log ((1 + (N : ℝ)⁻¹) / (1 - (N : ℝ)⁻¹)) := by
  let lower : ℝ := 1 - (N : ℝ)⁻¹
  let upper : ℝ := 1 + (N : ℝ)⁻¹
  have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hwidth : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hlower : 0 < lower := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  have horder : lower < upper := by dsimp [lower, upper]; linarith
  have hupper := hlower.trans horder
  have hintegrand : (fun frequency : ℝ => (motherResponse N frequency)^2 / |frequency|) =
      (Set.Ioo lower upper).indicator (fun frequency => frequency⁻¹) := by
    funext frequency
    by_cases hfrequency : frequency ∈ Set.Ioo lower upper
    · have hpos : 0 < frequency := hlower.trans hfrequency.1
      have hband := (motherResponse_support N frequency).2 hfrequency
      simp [motherResponse, hband, hfrequency, abs_of_pos hpos, one_div]
    · have hnoband : ¬ |frequency - 1| < (N : ℝ)⁻¹ :=
        fun h => hfrequency ((motherResponse_support N frequency).1 h)
      simp [motherResponse, hnoband, hfrequency]
  rw [hintegrand]
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioo_of_le horder.le]
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_inv₀.mono
    rw [Set.uIcc_of_le horder.le]
    intro frequency hfrequency
    exact Set.mem_compl_singleton_iff.2 (hlower.trans_le hfrequency.1).ne'
  · rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le horder.le]
    exact integral_inv_of_pos hlower hupper

private theorem motherResponse_calderon_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < ∫ frequency : ℝ, (motherResponse N frequency)^2 / |frequency| := by
  rw [(motherResponse_calderon N hN).2]
  have hN' : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hwidth : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hlower : 0 < 1 - (N : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  exact Real.log_pos ((one_lt_div hlower).2 (by linarith))

private theorem motherResponse_has_mother (N : ℕ) :
    ∃ ψ : Lp (α := ℝ) ℂ 2 volume,
      Lp.fourierTransformₗᵢ ℝ ℂ ψ =ᵐ[volume]
        (fun frequency : ℝ => (motherResponse N frequency : ℂ)) := by
  let response := (motherResponse_memLp N).toLp (fun frequency : ℝ =>
    (motherResponse N frequency : ℂ))
  refine ⟨(Lp.fourierTransformₗᵢ ℝ ℂ).symm response, ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (motherResponse_memLp N).coeFn_toLp

private theorem normSq_char {N : ℕ} [NeZero N] (k : ZMod N) :
    Complex.normSq (ZMod.stdAddChar k) = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.normSq_coe _

private theorem recover_power {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N)
    (hband : ∀ j, band (scaleFor k) j = if j = k then 1 else 0) :
    fourierPower x k = (N : ℝ)^2 * averagePower x (scaleFor k) := by
  classical
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hcoeff (t : ZMod N) :
      waveletCoeff x (scaleFor k) t =
        (N : ℂ)⁻¹ * (ZMod.stdAddChar (k * t) * (𝓕 x) k) := by
    rw [waveletCoeff, ZMod.invDFT_apply]
    simp only [smul_eq_mul, hband]
    congr 1
    trans ∑ j : ZMod N, if j = k then ZMod.stdAddChar (j * t) * (𝓕 x) j else 0
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = k <;> simp [h]
    · simp
  rw [averagePower]
  simp only [hcoeff, Complex.normSq_mul, normSq_char, Complex.normSq_inv, Complex.normSq_natCast,
    one_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, fourierPower]
  field_simp

private theorem zero_power_mean {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    fourierPower x 0 = (N : ℝ)^2 * Complex.normSq ((N : ℂ)⁻¹ * ∑ t, x t) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  simp only [fourierPower, ZMod.dft_apply_zero, Complex.normSq_mul, Complex.normSq_inv,
    Complex.normSq_natCast]
  field_simp

private theorem dc_ambiguity (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    ∃ x y : ZMod N → ℂ, (∀ t, conj (x t) = x t ∧ conj (y t) = y t) ∧
      (∀ a : ℝ, averagePower x a = averagePower y a) ∧
      fourierPower x 0 ≠ fourierPower y 0 := by
  classical
  let spike (k : ZMod N) : ℂ := if k = 0 then 1 else 0
  refine ⟨0, 𝓕⁻ spike, ?_, ?_, ?_⟩
  · intro t
    have hdc : 𝓕⁻ spike t = (N : ℂ)⁻¹ := by
      rw [ZMod.invDFT_apply, smul_eq_mul]
      trans (N : ℂ)⁻¹ * ∑ j : ZMod N, if j = 0 then 1 else 0
      · congr 1
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = 0 <;> simp [spike, h]
      · simp
    simp [hdc]
  · intro a
    have hnull : (fun k => band a k * (𝓕 (𝓕⁻ spike)) k) = 0 := by
      funext k
      rw [LinearEquiv.apply_symm_apply]
      by_cases h : k = 0
      · subst k
        have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        simp [band, motherResponse, not_lt.mpr (inv_le_one_of_one_le₀ hNreal)]
      · simp [spike, h]
    have hzero : (fun k => band a k * (𝓕 (0 : ZMod N → ℂ)) k) = 0 := by ext k; simp
    simp only [averagePower, waveletCoeff, hnull, hzero]
  · simp [fourierPower, spike]

private theorem band_is_real {N : ℕ} (a : ℝ) (k : ZMod N) :
    conj (band a k) = band a k := by
  simp [band]

end OMA.S_mo_265287

open OMA.S_mo_265287

/-- Exact power-only recovery for the global Fourier spectrum of a cyclic record. -/
theorem OMA.solution : type_of% @OMA.S_mo_265287.main := by
  intro N _ hN
  refine ⟨⟨motherResponse_has_mother N, (motherResponse_calderon N hN).1,
      motherResponse_calderon_pos N hN⟩, ?_, ?_, ?_, ?_, zero_power_mean, dc_ambiguity N hN⟩
  · intro scale
    refine ⟨wavelet_periodicKernel_periodic (band scale), ?_⟩
    intro t
    exact wavelet_periodicKernel_sample (band scale) t
  · intro x scale t
    exact wavelet_multiplier_eq_cyclicCorrelation (band scale) x (band_is_real scale) t
  · intro k hk q
    constructor
    · simp only [motherResponse, scaleFor, centered_integer_selection k q hk]
    · exact centered_integer_avoids_cutoff k q hk
  · intro x k hk
    apply recover_power x k
    intro j
    simp only [band, motherResponse, scaleFor, centered_frequency_selection k j hk]
    split_ifs <;> simp
