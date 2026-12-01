import OMAStatements.S_mo_390637
import Mathlib

open MeasureTheory
open scoped FourierTransform

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390637.main) := by
  intro H
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1, 2, one_pos, one_lt_two⟩
  let G : EuclideanSpace ℝ (Fin 1) → ℂ := fun v => (b v : ℂ)
  have hc : HasCompactSupport G := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let g := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ := 𝓕⁻ g
  have hf : (⇑f) = 𝓕⁻ G := SchwartzMap.fourierInv_coe g
  have hF : 𝓕 (⇑f) = G := by
    rw [hf]
    have hi : Integrable (𝓕 G) := by
      have := (𝓕 g).integrable (μ := volume)
      rw [SchwartzMap.fourier_coe] at this
      exact this
    exact Continuous.fourier_fourierInv_eq g.continuous g.integrable hi
  have hM : 0 < ∫ v, b v := b.integral_pos
  have hx : ∀ x, f x = ∫ v, Complex.exp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * Complex.I) • G v := by
    intro x
    rw [hf, Real.fourierInv_eq']
  have h0 : f 0 = ((∫ v, b v : ℝ) : ℂ) := by
    rw [hx, ← integral_complex_ofReal]
    simp [G]
  have hn : ∀ x v, ‖Complex.exp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * Complex.I) • G v‖ = b v := by
    intro x v
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg b.nonneg)
  have hle : ∀ x, ‖f x‖ ≤ ∫ v, b v := by
    intro x
    rw [hx]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall (hn x)))
  have hlt : ∀ x, x ≠ 0 → ‖f x‖ < ∫ v, b v := by
    intro x hx0
    refine lt_of_le_of_ne (hle x) fun heq => ?_
    have hz : f x ≠ 0 := norm_pos_iff.1 (by rw [heq]; exact hM)
    obtain ⟨c, hc1, hc2⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * f x = (‖f x‖ : ℂ) := by
      refine ⟨(‖f x‖ : ℂ) / f x, ?_, div_mul_cancel₀ _ hz⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
    let φ : EuclideanSpace ℝ (Fin 1) → ℂ := fun v =>
      Complex.exp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * Complex.I) • G v
    have hφc : Continuous φ := by
      have : Continuous G := g.continuous
      fun_prop
    have hφi : Integrable φ := b.integrable.mono' hφc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => (hn x v).le)
    have hre : Integrable (fun v => (c * φ v).re) := (hφi.const_mul c).re
    have hint : ∫ v, (c * φ v).re = ∫ v, b v := by
      have h1 := integral_re (hφi.const_mul c)
      have hφ : ∫ v, φ v = f x := (hx x).symm
      rw [integral_const_mul, hφ, hc2] at h1
      exact h1.trans ((Complex.ofReal_re _).trans heq)
    have hbound : ∀ v, 0 ≤ b v - (c * φ v).re := by
      intro v
      have := Complex.re_le_norm (c * φ v)
      rw [norm_mul, hc1, one_mul, show ‖φ v‖ = b v from hn x v] at this
      linarith
    have hzero : (fun v => b v - (c * φ v).re) = 0 := by
      have hcont : Continuous (fun v => b v - (c * φ v).re) :=
        b.continuous.sub (Complex.continuous_re.comp (continuous_const.mul hφc))
      refine (hcont.ae_eq_iff_eq volume continuous_zero).1 ?_
      refine (integral_eq_zero_iff_of_nonneg hbound (b.integrable.sub hre)).1 ?_
      rw [integral_sub b.integrable hre, hint, sub_self]
    have key : ∀ v, b v = 1 →
        (c * Complex.exp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * Complex.I)).re = 1 := by
      intro v hv
      have := congrFun hzero v
      simp only [φ, G, hv, Pi.zero_apply, Complex.ofReal_one, smul_eq_mul, mul_one] at this
      linarith
    have hcre : c.re = 1 := by
      simpa using key 0 (b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le))
    have hc3 : c = 1 := by
      have h2 := Complex.sq_norm c
      rw [hc1, Complex.normSq_apply, hcre] at h2
      have : c.im = 0 := mul_self_eq_zero.1 (by linarith)
      exact Complex.ext hcre this
    have hn0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨t, ht, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖x‖ ≤ 1 ∧ t * ‖x‖ ^ 2 < 1 := by
      have hD : 0 < ‖x‖ ^ 2 + ‖x‖ + 1 := by positivity
      refine ⟨(‖x‖ ^ 2 + ‖x‖ + 1)⁻¹, inv_pos.2 hD, ?_, ?_⟩
      · rw [inv_mul_le_iff₀ hD]
        nlinarith
      · rw [inv_mul_lt_iff₀ hD]
        nlinarith
    have hv : b (t • x) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
      exact ht1)
    have h3 := key _ hv
    rw [hc3, one_mul, Complex.exp_ofReal_mul_I_re, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h3
    have h4 : 0 < 2 * Real.pi * (t * ‖x‖ ^ 2) := by positivity
    have h5 : 2 * Real.pi * (t * ‖x‖ ^ 2) < 2 * Real.pi :=
      mul_lt_of_lt_one_right (by positivity) ht2
    exact h4.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h5).1 h3)
  have hlim : Filter.Tendsto (fun n : ℕ => ∫ x, (‖f x‖ / ∫ v, b v) ^ (n + 1)) Filter.atTop
      (nhds (∫ _ : EuclideanSpace ℝ (Fin 1), (0 : ℝ))) := by
    have hr : ∀ x, 0 ≤ ‖f x‖ / (∫ v, b v) ∧ ‖f x‖ / (∫ v, b v) ≤ 1 := fun x =>
      ⟨div_nonneg (norm_nonneg _) hM.le, (div_le_one hM).2 (hle x)⟩
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ / ∫ v, b v)
      (fun n => ?_) (f.integrable.norm.div_const _) (fun n => ?_) ?_
    · exact ((f.continuous.norm.div_const _).pow _).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (pow_nonneg (hr x).1 _)]
      exact pow_le_of_le_one (hr x).1 (hr x).2 n.succ_ne_zero
    · filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin 1))] with x hx0
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (hr x).1
        ((div_lt_one hM).2 (hlt x hx0))).comp (Filter.tendsto_add_atTop_nat 1)
  rw [integral_zero] at hlim
  have hV1 : 0 < (volume (tsupport G)).toReal + 1 := by positivity
  obtain ⟨n, hN⟩ := (hlim.eventually_lt_const (inv_pos.2 hV1)).exists
  have hm : n + 1 ≠ 0 := n.succ_ne_zero
  have h := H 1 f (tsupport G) (isClosed_tsupport G).measurableSet (congrArg tsupport hF).subset
    ((n + 1 : ℕ) : ENNReal) ⊤ (by exact_mod_cast Nat.le_add_left 1 n) le_top
  rw [(f.memLp ((n + 1 : ℕ) : ENNReal) volume).eLpNorm_eq_integral_rpow_norm
    (by exact_mod_cast hm) (ENNReal.natCast_ne_top _)] at h
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_top, div_zero, sub_zero,
    Real.rpow_natCast] at h
  have hfin : volume (tsupport G) ≠ ⊤ := hc.isCompact.measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at h
  have hS : ENNReal.ofReal (∫ v, b v) ≤ eLpNorm f ⊤ volume := by
    have h1 : (fun x => min ‖f x‖ₑ (eLpNorm f ⊤ volume)) = fun x => ‖f x‖ₑ := by
      refine (Continuous.ae_eq_iff_eq volume
        ((continuous_enorm.comp f.continuous).min continuous_const)
        (continuous_enorm.comp f.continuous)).1 ?_
      rw [eLpNorm_exponent_top]
      filter_upwards [ae_le_eLpNormEssSup (f := (⇑f)) (μ := volume)] with x hx
      exact min_eq_left hx
    have h2 : ‖f 0‖ₑ ≤ eLpNorm f ⊤ volume := min_eq_left_iff.1 (congrFun h1 0)
    have h3 : ENNReal.ofReal ‖f 0‖ = ‖f 0‖ₑ := by
      simp [ENNReal.ofReal, norm_toNNReal, enorm_eq_nnnorm]
    have h4 : ‖f 0‖ = ∫ v, b v := by
      rw [h0, Complex.norm_real, Real.norm_of_nonneg hM.le]
    rw [← h4, h3]
    exact h2
  have hI0 : 0 ≤ ∫ x, ‖f x‖ ^ (n + 1) :=
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have h4 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hI0 _))).1 (hS.trans h)
  rw [one_div, ← Real.mul_rpow ENNReal.toReal_nonneg hI0] at h4
  have hI : ∫ x, ‖f x‖ ^ (n + 1)
      = (∫ v, b v) ^ (n + 1) * ∫ x, (‖f x‖ / ∫ v, b v) ^ (n + 1) := by
    rw [← integral_const_mul]
    congr 1
    ext x
    rw [← mul_pow, mul_div_cancel₀ _ hM.ne']
  have h5 : (volume (tsupport G)).toReal * (∫ x, ‖f x‖ ^ (n + 1)) < (∫ v, b v) ^ (n + 1) := by
    rw [hI, mul_left_comm]
    refine mul_lt_of_lt_one_right (pow_pos hM _) ?_
    have hJ : 0 ≤ ∫ x, (‖f x‖ / ∫ v, b v) ^ (n + 1) :=
      integral_nonneg fun _ => pow_nonneg (div_nonneg (norm_nonneg _) hM.le) _
    have := mul_lt_mul_of_pos_left hN hV1
    rw [mul_inv_cancel₀ hV1.ne'] at this
    nlinarith
  have h6 := Real.rpow_lt_rpow (mul_nonneg ENNReal.toReal_nonneg hI0) h5
    (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast hM.le hm] at h6
  exact absurd h4 (not_le.2 h6)
