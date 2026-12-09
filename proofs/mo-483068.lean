import OMAStatements.S_mo_483068

/-
Crux. For every φ : ℝ → ℝ, if Admissible φ, then
(∫ x in Ioi (0 : ℝ), (1 - φ x) / x ^ 2) =
  (2 * Real.pi ^ 2) * ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re,
and the spatial integrand is integrable on Ioi 0.
-/

open MeasureTheory Set
open scoped FourierTransform SchwartzMap

private abbrev pos : Set ℝ := Ioi 0

private lemma expCos (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-s * x) * Real.cos x) pos ∧
    (∫ x in pos, Real.exp (-s * x) * Real.cos x) = s / (s ^ 2 + 1) := by
  let z : ℂ := -(s : ℂ) + Complex.I
  have hz : z.re < 0 := by simpa [z] using neg_neg_of_pos hs
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have hpoint (x : ℝ) :
      (Complex.exp (z * (x : ℂ))).re = Real.exp (-s * x) * Real.cos x := by
    rw [Complex.exp_re]
    simp [z, Complex.mul_re, Complex.mul_im]
  constructor
  · exact (Complex.reCLM.integrable_comp hi).congr (Filter.Eventually.of_forall hpoint)
  · simp_rw [← hpoint]
    change (∫ x in pos, RCLike.re (Complex.exp (z * (x : ℂ)))) = _
    rw [integral_re hi, integral_exp_mul_complex_Ioi hz]
    simp [← neg_div, neg_div, div_eq_mul_inv, Complex.inv_re, Complex.normSq_apply, z, pow_two]

private lemma baseKernel :
    IntegrableOn (fun x : ℝ => (1 - Real.cos x) / x ^ 2) pos ∧
    (∫ x in pos, (1 - Real.cos x) / x ^ 2) = Real.pi / 2 := by
  let f (x s : ℝ) := s * (Real.exp (-s * x) * (1 - Real.cos x))
  have hxe (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun x => f x s) pos ∧ (∫ x in pos, f x s) = (1 + s ^ 2)⁻¹ := by
    have ha := integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0
    have hb := expCos s hs
    have hsplit (x : ℝ) : f x s =
        s * (Real.exp (-s * x) - Real.exp (-s * x) * Real.cos x) := by
      dsimp [f]
      ring
    simp_rw [hsplit]
    refine ⟨(ha.sub hb.1).const_mul s, ?_⟩
    rw [integral_const_mul, integral_sub ha hb.1, hb.2,
      integral_exp_mul_Ioi (neg_neg_of_pos hs)]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    have hd : s ^ 2 + 1 ≠ 0 := by positivity
    have hd' : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp [hs.ne', hd, hd']
    <;> ring
  have hprod : Integrable (Function.uncurry f)
      ((volume.restrict pos).prod (volume.restrict pos)) := by
    apply (integrable_prod_iff' (by fun_prop)).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (s := pos) measurableSet_Ioi] with s hs
      exact (hxe s hs).1
    · refine (integrable_inv_one_add_sq.integrableOn (s := pos)).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := pos) measurableSet_Ioi] with s hs
      rw [← (hxe s hs).2]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact (Real.norm_of_nonneg
        (mul_nonneg hs.le (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one x))))).symm
  have hye (x : ℝ) (hx : 0 < x) :
      (∫ s in pos, f x s) = (1 - Real.cos x) / x ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hx
    have hg : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
    norm_num [hg, Real.rpow_two] at h
    have he (s : ℝ) : f x s =
        (s * Real.exp (-(x * s))) * (1 - Real.cos x) := by
      dsimp [f]
      ring_nf
    simp_rw [he]
    rw [integral_mul_const, h]
    ring
  have hi := hprod.integral_prod_left
  have hcongr : (fun x => ∫ s in pos, f x s) =ᵐ[volume.restrict pos]
      (fun x => (1 - Real.cos x) / x ^ 2) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := pos) measurableSet_Ioi] with x hx
    exact hye x hx
  refine ⟨hi.congr hcongr, ?_⟩
  rw [← integral_congr_ae hcongr, integral_integral_swap hprod]
  calc
    (∫ s in pos, ∫ x in pos, f x s) = ∫ s in pos, (1 + s ^ 2)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioi (fun s hs => (hxe s hs).2)
    _ = _ := by simp [pos]

private lemma scaledKernel (a : ℝ) :
    IntegrableOn (fun x : ℝ => (1 - Real.cos (a * x)) / x ^ 2) pos ∧
    (∫ x in pos, (1 - Real.cos (a * x)) / x ^ 2) = |a| * (Real.pi / 2) := by
  by_cases ha : a = 0
  · simp [ha]
  let k (x : ℝ) := (1 - Real.cos x) / x ^ 2
  have hp : 0 < |a| := abs_pos.mpr ha
  have he (x : ℝ) : (1 - Real.cos (a * x)) / x ^ 2 =
      |a| ^ 2 * k (|a| * x) := by
    by_cases hx : x = 0
    · simp [hx, k]
    have hc : Real.cos (|a| * x) = Real.cos (a * x) := by
      rcases le_total 0 a with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
    dsimp [k]
    rw [hc]
    field_simp
  simp_rw [he]
  refine ⟨?_, ?_⟩
  · apply Integrable.const_mul
    exact (integrableOn_Ioi_comp_mul_left_iff k 0 hp).2 (by simpa [k] using baseKernel.1)
  · rw [integral_const_mul, integral_comp_mul_left_Ioi k 0 hp]
    simp only [mul_zero, smul_eq_mul]
    change |a| ^ 2 * (|a|⁻¹ * (∫ x in pos, (1 - Real.cos x) / x ^ 2)) = _
    rw [baseKernel.2]
    field_simp

open OMA.S_mo_483068

private lemma spatialIdentity (φ : ℝ → ℝ) (hφ : Admissible φ) :
    IntegrableOn (fun x => (1 - φ x) / x ^ 2) pos ∧
    (∫ x in pos, (1 - φ x) / x ^ 2) =
      (2 * Real.pi ^ 2) * ∫ t in pos, t * (𝓕 (fun x => (φ x : ℂ)) t).re := by
  obtain ⟨hc, he, hs, _, hzero, hF, htw⟩ := hφ
  let C (x : ℝ) : ℂ := φ x
  let F := 𝓕 C
  have hcC : Continuous C := Complex.continuous_ofReal.comp hc
  have hcpt : HasCompactSupport C := by
    apply (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    simpa [C, Function.support] using hs
  have hC : Integrable C := hcC.integrable_of_hasCompactSupport hcpt
  have hFe (t : ℝ) : F (-t) = F t := by
    change 𝓕 C (-t) = 𝓕 C t
    rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
    rw [show (fun x => C (-x)) = C from funext (fun x => by simp [C, he x])]
  have hFc : Continuous F := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hC
  have hweight : Integrable (fun t : ℝ => t * (F t).re) := by
    have h := Complex.reCLM.integrable_comp htw
    simpa [C, F, Complex.mul_re] using h
  have hnormWeight : Integrable (fun t : ℝ => |t| * |(F t).re|) := by
    simpa only [Real.norm_eq_abs, abs_mul] using hweight.norm
  let q (x t : ℝ) : ℂ :=
    Complex.exp ((↑(2 * Real.pi * (t * x)) : ℂ) * Complex.I) * F t
  have hq (x : ℝ) : Integrable (q x) := by
    have hm : AEStronglyMeasurable (q x) volume := by unfold q; fun_prop
    refine (show Integrable F from hF).mono hm ?_
    filter_upwards [] with t
    simp [q, norm_mul, Complex.norm_exp, Complex.mul_re]
  have hinv (x : ℝ) : (∫ t, (q x t).re) = φ x := by
    change (∫ t, RCLike.re (q x t)) = _
    rw [integral_re (hq x)]
    have A : (∫ t, q x t) = C x := by
      have B := hC.fourierInv_fourier_eq hF (v := x) hcC.continuousAt
      simpa only [Real.fourierInv_eq', Real.inner_apply, smul_eq_mul, q, F] using B
    rw [A]
    rfl
  have hcos (x : ℝ) : (∫ t, Real.cos (2 * Real.pi * (t * x)) * (F t).re) = φ x := by
    have hpoint (t : ℝ) : Real.cos (2 * Real.pi * (t * x)) * (F t).re =
        ((q x t).re + (q (-x) t).re) / 2 := by
      simp [q, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im,
        mul_neg, Real.cos_neg, Real.sin_neg]
    have hqr (y : ℝ) : Integrable (fun t => (q y t).re) :=
      Complex.reCLM.integrable_comp (hq y)
    simp_rw [hpoint]
    rw [integral_div, integral_add (hqr x) (hqr (-x)), hinv, hinv, he x]
    ring
  have hr : Integrable (fun t => (F t).re) := Complex.reCLM.integrable_comp hF
  have hcosInt (x : ℝ) : Integrable (fun t => Real.cos (2 * Real.pi * (t * x)) * (F t).re) := by
    refine hr.mono (by fun_prop) ?_
    filter_upwards [] with t
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  let K (t x : ℝ) := (1 - Real.cos (2 * Real.pi * (t * x))) / x ^ 2
  have hk (t : ℝ) : IntegrableOn (K t) pos ∧
      (∫ x in pos, K t x) = Real.pi ^ 2 * |t| := by
    obtain ⟨hi, hv⟩ := scaledKernel (2 * Real.pi * t)
    simp only [K, ← mul_assoc]
    refine ⟨hi, hv.trans ?_⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    ring
  let f (t x : ℝ) := K t x * (F t).re
  have hprod : Integrable (Function.uncurry f) (volume.prod (volume.restrict pos)) := by
    have hm : Measurable (Function.uncurry f) := by
      unfold Function.uncurry f K
      fun_prop
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun t => ?_), ?_⟩
    · exact (hk t).1.mul_const (F t).re
    change Integrable (fun t => ∫ x in pos, ‖f t x‖)
    have heq (t : ℝ) : (∫ x in pos, ‖f t x‖) = Real.pi ^ 2 * (|t| * |(F t).re|) := by
      have hp (x : ℝ) : 0 ≤ K t x :=
        div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
      simp_rw [f, norm_mul, Real.norm_of_nonneg (hp _), Real.norm_eq_abs ((F t).re)]
      rw [integral_mul_const, (hk t).2]
      ring
    simp_rw [heq]
    exact hnormWeight.const_mul _
  have hsp (x : ℝ) : (∫ t, f t x) = (1 - φ x) / x ^ 2 := by
    have hex (t : ℝ) : f t x =
        ((F t).re - Real.cos (2 * Real.pi * (t * x)) * (F t).re) / x ^ 2 := by
      dsimp [f, K]
      ring
    simp_rw [hex]
    have hr0 : (∫ t, (F t).re) = 1 := by simpa using (hcos 0).trans hzero
    rw [integral_div, integral_sub hr (hcosInt x), hcos, hr0]
  have hfint := hprod.integral_prod_right
  refine ⟨hfint.congr (Filter.Eventually.of_forall hsp), ?_⟩
  simp_rw [← hsp]
  rw [← integral_integral_swap hprod]
  have hfx (t : ℝ) : (∫ x in pos, f t x) = Real.pi ^ 2 * (|t| * (F t).re) := by
    rw [show (fun x => f t x) = fun x => K t x * (F t).re from rfl,
      integral_mul_const, (hk t).2]
    ring
  simp_rw [hfx]
  rw [integral_const_mul]
  have habs (t : ℝ) : |t| * (F t).re = |t| * (F |t|).re := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · simp [abs_of_nonpos ht, hFe]
  simp_rw [habs]
  rw [integral_comp_abs (f := fun t => t * (F t).re)]
  ring

private lemma invSquareTail (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Ioi r) ∧
    (∫ x in Ioi r, 1 / x ^ 2) = 1 / r := by
  have he (x : ℝ) (hx : x ∈ Ioi r) : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
    rw [Real.rpow_neg (hr.trans hx).le, Real.rpow_two, one_div]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).congr_fun he
    measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr]
  norm_num [Real.rpow_neg hr.le, one_div]

private lemma bumpAdmissible (b : ContDiffBump (0 : ℝ)) (hb : b.rOut = 1) :
    Admissible b := by
  have hC : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let S : 𝓢(ℝ, ℂ) := hC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨(b.contDiff (n := 0)).continuous, b.neg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b.support_eq, hb]
    intro x hx
    have h : |x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    exact ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  · intro x
    rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  · exact (𝓕 S).integrable
  · apply (integrable_norm_iff (by
      change AEStronglyMeasurable (fun t : ℝ => (t : ℂ) * (𝓕 S) t) volume
      exact (Complex.continuous_ofReal.mul (𝓕 S).continuous).aestronglyMeasurable)).mp
    simp only [norm_mul, Complex.norm_real]
    change Integrable (fun t : ℝ => ‖t‖ * ‖(𝓕 S) t‖)
    have h := (𝓕 S).integrable_pow_mul volume 1
    simp only [pow_one] at h
    exact h

theorem OMA.solution : type_of% @OMA.S_mo_483068.main := by
  constructor
  · intro φ hφ
    have h := spatialIdentity φ hφ
    have hnonneg (x : ℝ) : 0 ≤ (1 - φ x) / x ^ 2 :=
      div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (hφ.2.2.2.1 _))) (sq_nonneg _)
    have htail : (∫ x in Ioi (1 : ℝ), (1 - φ x) / x ^ 2) = 1 := by
      calc
        _ =  ∫ x in Ioi (1 : ℝ), 1 / x ^ 2 := ?_
        _ = 1 := by simpa using (invSquareTail 1 zero_lt_one).2
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hz : φ x = 0 := by
        by_contra hn
        have hm : x ∈ Icc (-1 : ℝ) 1 := hφ.2.2.1 (Function.mem_support.mpr hn)
        exact (not_lt_of_ge hm.2) hx
      simp [hz]
    have hle : (∫ x in Ioi (1 : ℝ), (1 - φ x) / x ^ 2) ≤
        ∫ x in pos, (1 - φ x) / x ^ 2 :=
      setIntegral_mono_set h.1 (Filter.Eventually.of_forall hnonneg)
        (Filter.Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
    rw [htail, h.2] at hle
    have hπ : 0 < 2 * Real.pi ^ 2 := by positivity
    exact (div_le_iff₀ hπ).2 (by simpa [mul_comm] using hle)
  · intro ε hε
    let r : ℝ := 1 / (1 + ε * Real.pi ^ 2)
    have hd : 0 < 1 + ε * Real.pi ^ 2 := by positivity
    have hr : 0 < r := by dsimp [r]; positivity
    have hr1 : r < 1 := by
      dsimp [r]
      apply (div_lt_one hd).2
      have : 0 < ε * Real.pi ^ 2 := by positivity
      linarith
    let b : ContDiffBump (0 : ℝ) := ⟨r, 1, hr, hr1⟩
    have hb := bumpAdmissible b rfl
    refine ⟨b, hb, ?_⟩
    have h := spatialIdentity b hb
    have hz : (∫ x in pos, (1 - b x) / x ^ 2) =
        ∫ x in Ioi r, (1 - b x) / x ^ 2 := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioi_subset_Ioi hr.le) ?_
      intro x hx
      have hx0 : 0 < x := hx.1
      have hxr : x ≤ r := le_of_not_gt hx.2
      have hxb : x ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_pos hx0, b] using hxr
      rw [b.one_of_mem_closedBall hxb, sub_self, zero_div]
    have hle := setIntegral_mono_on (h.1.mono_set (Ioi_subset_Ioi hr.le))
      (invSquareTail r hr).1 measurableSet_Ioi (fun x _ =>
        div_le_div_of_nonneg_right (by linarith [b.nonneg' x]) (sq_nonneg x))
    rw [(invSquareTail r hr).2, ← hz, h.2] at hle
    have hπ : 0 < 2 * Real.pi ^ 2 := by positivity
    have hrinv : 1 / r = 1 + ε * Real.pi ^ 2 := by simp [r, one_div]
    rw [hrinv] at hle
    have hstrict : 1 + ε * Real.pi ^ 2 < (1 / (2 * Real.pi ^ 2) + ε) * (2 * Real.pi ^ 2) := by
      have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hpos : 0 < ε * Real.pi ^ 2 := by positivity
      field_simp
      nlinarith
    apply (lt_of_mul_lt_mul_right ?_ hπ.le)
    exact (mul_comm _ _).trans_le hle |>.trans_lt hstrict

