import OMAStatements.S_mo_471273

-- Problem: mo-471273 (statement written in this run, statements/mo-471273.lean)
-- Credit: @julianibarz

open MeasureTheory ProbabilityTheory Set OMA.S_mo_471273
open scoped ENNReal Real

namespace OMA.Mo471273

-- Convert the scaled beta identity to a real integral on the overlap of the Gamma densities.
lemma betaReal {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    (∫ y in Ioo 0 x, y ^ (a - 1) * (x - y) ^ (b - 1)) =
      x ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have h := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hx
  rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo] at h
  have hg := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)
  rw [hg] at h
  have hcast : (∫ y in Ioo (0 : ℝ) x, (y : ℂ) ^ ((a : ℂ) - 1) *
        ((x : ℂ) - y) ^ ((b : ℂ) - 1)) =
      ↑(∫ y in Ioo (0 : ℝ) x, y ^ (a - 1) * (x - y) ^ (b - 1)) := by
    calc
      _ = ∫ y in Ioo (0 : ℝ) x, ((y ^ (a - 1) * (x - y) ^ (b - 1) : ℝ) : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro y hy
        simp only [Complex.ofReal_mul, Complex.ofReal_cpow hy.1.le,
          Complex.ofReal_cpow (sub_nonneg.mpr hy.2.le), Complex.ofReal_sub, Complex.ofReal_one]
      _ = _ := integral_complex_ofReal
  rw [hcast] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow hx.le,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, ← Complex.Gamma_ofReal] using h

lemma gammaMeas (a : ℝ) : Measurable (gammaPDF a 1) :=
  (measurable_gammaPDFReal _ _).ennreal_ofReal

lemma pdfGamma {a : ℝ} (ha : 0 < a) : IsPDF (gammaPDFReal a 1) := by
  refine ⟨measurable_gammaPDFReal _ _, gammaPDFReal_nonneg ha zero_lt_one, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (gammaPDFReal_nonneg ha zero_lt_one)) (by fun_prop)]
  change (∫⁻ x, gammaPDF a 1 x).toReal = 1
  rw [lintegral_gammaPDF_eq_one ha zero_lt_one, ENNReal.toReal_one]

lemma lcGamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lconvolution (gammaPDF a 1) (gammaPDF b 1) volume =ᵐ[volume] gammaPDF (a+b) 1 := by
  filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with x hx
  simp only [lconvolution_def, ← sub_eq_neg_add]
  by_cases hxpos : 0 < x
  · let B : ℝ → ℝ := fun y => y ^ (a - 1) * (x - y) ^ (b - 1)
    let C : ℝ := (Real.Gamma a)⁻¹ * (Real.Gamma b)⁻¹ * Real.exp (-x)
    have hC : 0 < C := by dsimp [C]; positivity
    have hBint : IntegrableOn B (Ioo 0 x) := by
      by_contra hn
      have h0 := integral_undef hn
      change (∫ y in Ioo 0 x, y ^ (a - 1) * (x-y) ^ (b - 1)) = 0 at h0
      rw [betaReal ha hb hxpos] at h0
      exact (ne_of_gt (by positivity)) h0
    have he : (fun y => gammaPDF a 1 y * gammaPDF b 1 (x-y)) =ᵐ[volume]
        (Ioo 0 x).indicator (fun y => ENNReal.ofReal (C * B y)) := by
      filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ),
        (volume : Measure ℝ).ae_ne x] with y hy hyx
      by_cases hy0 : y < 0
      · simp [gammaPDF_of_neg hy0, indicator_of_notMem (show y ∉ Ioo 0 x from fun h => hy0.not_gt h.1)]
      by_cases hy1 : x < y
      · simp [gammaPDF_of_neg (sub_neg.mpr hy1),
          indicator_of_notMem (show y ∉ Ioo 0 x from fun h => hy1.not_gt h.2)]
      have hy' : 0 < y := lt_of_le_of_ne (le_of_not_gt hy0) hy.symm
      have hyx' : y < x := lt_of_le_of_ne (le_of_not_gt hy1) hyx
      rw [indicator_of_mem (show y ∈ Ioo 0 x from ⟨hy',hyx'⟩),
        gammaPDF_of_nonneg hy'.le, gammaPDF_of_nonneg (sub_nonneg.mpr hyx'.le)]
      simp only [Real.one_rpow, one_mul, one_div]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply congrArg ENNReal.ofReal
      dsimp [C,B]
      rw [show Real.exp (-x) = Real.exp (-y) * Real.exp (-(x-y)) by rw [← Real.exp_add]; congr 1; ring]
      ring
    rw [lintegral_congr_ae he, lintegral_indicator measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal (hBint.const_mul C)]
    · rw [integral_const_mul]
      change ENNReal.ofReal (C * (∫ y in Ioo 0 x, y ^ (a-1) * (x-y) ^ (b-1))) = _
      rw [betaReal ha hb hxpos, gammaPDF_of_nonneg hxpos.le]
      simp only [Real.one_rpow, one_mul, one_div, C]
      apply congrArg ENNReal.ofReal
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
        (Real.Gamma_pos_of_pos (add_pos ha hb)).ne']
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact ae_of_all _ fun y hy => mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hy.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _))
  · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx
    rw [gammaPDF_of_neg hxneg]
    calc
      _ = ∫⁻ y : ℝ, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro y
        by_cases hy : y < 0
        · rw [gammaPDF_of_neg hy, zero_mul]
        · rw [gammaPDF_of_neg (show x-y < 0 by linarith [le_of_not_gt hy]), mul_zero]
      _ = 0 := lintegral_zero

noncomputable abbrev lc (f g : ℝ → ℝ≥0∞) := lconvolution f g volume

lemma lcCongr {f f' g g' : ℝ → ℝ≥0∞} (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    lc f g = lc f' g' := by
  have aux : ∀ (k : ℝ → ℝ≥0∞) {u v : ℝ → ℝ≥0∞}, u =ᵐ[volume] v → lc u k = lc v k := by
    intro k u v h
    funext x
    apply lintegral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  calc
    lc f g = lc f' g := aux _ hf
    _ = lc g f' := lconvolution_comm
    _ = lc g' f' := aux _ hg
    _ = lc f' g' := lconvolution_comm

noncomputable def reflect (f : ℝ → ℝ≥0∞) (x : ℝ) := f (-x)

lemma reflectMeas {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (reflect f) :=
  hf.comp measurable_neg

lemma reflectAE {f g : ℝ → ℝ≥0∞} (h : f =ᵐ[volume] g) : reflect f =ᵐ[volume] reflect g :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq h

lemma reflectLc (f g : ℝ → ℝ≥0∞) : reflect (lc f g) = lc (reflect f) (reflect g) := by
  funext x
  simp only [reflect, lconvolution_def]
  rw [← lintegral_neg_eq_self]
  apply lintegral_congr
  intro y
  simp [add_comm]

lemma lcMass {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, lc f g x) = (∫⁻ x, f x) * (∫⁻ x, g x) := by
  simp only [lconvolution_def]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have aux (y : ℝ) : (∫⁻ x : ℝ, f y * g (-y + x)) = f y * ∫⁻ x, g x := by
    have hm : Measurable (fun x : ℝ => g (-y + x)) := hg.comp (measurable_const.add measurable_id)
    rw [lintegral_const_mul _ hm]
    rw [lintegral_add_left_eq_self g]
  simp_rw [aux]
  rw [lintegral_mul_const _ hf]

lemma pdfOfMass {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hm : (∫⁻ x, f x) = 1) :
    IsPDF (fun x => (f x).toReal) ∧
      (fun x => ENNReal.ofReal (f x).toReal) =ᵐ[volume] f := by
  have ht := ae_lt_top hf (by rw [hm]; exact ENNReal.one_ne_top)
  refine ⟨⟨hf.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_⟩, ?_⟩
  · rw [integral_toReal hf.aemeasurable ht, hm, ENNReal.toReal_one]
  · filter_upwards [ht] with x hx
    exact ENNReal.ofReal_toReal hx.ne

lemma lcShuffle {f g u v : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v) :
    lc (lc f g) (lc u v) = lc (lc f u) (lc g v) := by
  calc
    _ = lc f (lc g (lc u v)) := (lconvolution_assoc hf hg (measurable_lconvolution _ hu hv)).symm
    _ = lc f (lc (lc g u) v) := congrArg (lc f) (lconvolution_assoc hg hu hv)
    _ = lc f (lc (lc u g) v) := congrArg (fun k => lc f (lc k v)) lconvolution_comm
    _ = lc f (lc u (lc g v)) := congrArg (lc f) (lconvolution_assoc hu hg hv).symm
    _ = _ := lconvolution_assoc hf hu (measurable_lconvolution _ hg hv)

-- A convolution semigroup supplies a density root at time 1 / (n + 1).
lemma powersOfSemigroup (d : ℝ → ℝ → ℝ≥0∞)
    (hadd : ∀ {a b : ℝ}, 0 < a → 0 < b → lc (d a) (d b) =ᵐ[volume] d (a+b))
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : f =ᵐ[volume] d a) (n : ℕ) :
    lconvPow f n =ᵐ[volume] d ((↑n + 1) * a) := by
  induction n with
  | zero => simpa [lconvPow] using hf
  | succ n ih =>
    simp only [lconvPow]
    change lc (lconvPow f n) f =ᵐ[volume] _
    rw [lcCongr ih hf, Nat.cast_succ, show (↑n + 1 + 1) * a = (↑n + 1) * a + a by ring]
    exact hadd (by positivity) ha

lemma infDivOfSemigroup (d : ℝ → ℝ → ℝ≥0∞)
    (hadd : ∀ {a b : ℝ}, 0 < a → 0 < b → lc (d a) (d b) =ᵐ[volume] d (a+b))
    (hmeas : ∀ a, Measurable (d a))
    (hmass : ∀ {a : ℝ}, 0 < a → (∫⁻ x, d a x) = 1)
    (q : ℝ → ℝ) (hq : IsPDF q) (hq' : d 1 =ᵐ[volume] fun x => ENNReal.ofReal (q x)) :
    IsInfDivPDF q := by
  refine ⟨hq, fun n => ?_⟩
  let a : ℝ := (↑n + 1)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hpdf, heq⟩ := pdfOfMass (hmeas a) (hmass ha)
  refine ⟨fun x => (d a x).toReal, hpdf, ?_⟩
  have hp := powersOfSemigroup d hadd ha heq n
  have ha' : (↑n + 1 : ℝ) * a = 1 := mul_inv_cancel₀ (by positivity)
  rw [ha'] at hp
  exact hp.trans hq'

noncomputable abbrev exponential := gammaPDFReal 1 1

noncomputable def laplace (x : ℝ) : ℝ := Real.exp (-|x|) / 2

lemma exponentialApply (x : ℝ) : exponential x = if 0 ≤ x then Real.exp (-x) else 0 := by
  simp [gammaPDFReal, Real.Gamma_one]

lemma laplacePos (x : ℝ) : 0 < laplace x := by unfold laplace; positivity

lemma laplaceMeas : Measurable laplace := by unfold laplace; fun_prop

lemma expProduct (x y : ℝ) :
    exponential (y-x) * exponential y =
      (Ici (max 0 x)).indicator (fun y => Real.exp x * Real.exp ((-2 : ℝ) * y)) y := by
  rw [exponentialApply, exponentialApply]
  by_cases h : max 0 x ≤ y
  · rw [indicator_of_mem (show y ∈ Ici (max 0 x) from h), if_pos (sub_nonneg.mpr ((le_max_right _ _).trans h)),
      if_pos ((le_max_left _ _).trans h), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · rw [indicator_of_notMem (show y ∉ Ici (max 0 x) from h)]
    by_cases hy : 0 ≤ y
    · have hyx : y < x := lt_of_not_ge fun hx => h (max_le hy hx)
      rw [if_neg (sub_neg.mpr hyx).not_ge, zero_mul]
    · rw [if_neg hy, mul_zero]

lemma expProductInt (x : ℝ) : Integrable (fun y => exponential (y-x) * exponential y) := by
  simp only [expProduct]
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  exact ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (max 0 x))).const_mul _

lemma expProductIntegral (x : ℝ) : (∫ y, exponential (y-x) * exponential y) = laplace x := by
  simp only [expProduct, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
  unfold laplace
  have h : x + -2 * max 0 x = -|x| := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_right hx, abs_of_nonneg hx]; ring
    · rw [max_eq_left (le_of_not_ge hx), abs_of_neg (lt_of_not_ge hx)]; ring
  rw [show Real.exp x * (-Real.exp (-2 * max 0 x) / -2) =
    Real.exp (x + -2 * max 0 x) / 2 by rw [Real.exp_add]; ring, h]

lemma exponentialFourier (ξ : ℝ) :
    fourierTransform exponential ξ = -1 / (-Complex.I * (ξ : ℂ) - 1) := by
  unfold fourierTransform
  have hre : (-Complex.I * (ξ : ℂ) - 1).re < 0 := by simp [Complex.mul_re]
  have he : (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (exponential x : ℂ)) =
      (Ici (0 : ℝ)).indicator (fun x : ℝ => Complex.exp
        ((-Complex.I * (ξ : ℂ) - 1) * (x : ℂ))) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), exponentialApply, if_pos hx,
        Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
      congr 1
      ring
    · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx), exponentialApply, if_neg hx, Complex.ofReal_zero, mul_zero]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi hre]
  simp

lemma laplaceFourier (hpdf : IsPDF laplace) (ξ : ℝ) :
    fourierTransform laplace ξ = 1 / ((-Complex.I * (ξ : ℂ) - 1) *
      (-Complex.I * (ξ : ℂ) + 1)) * (-1) := by
  let A : ℂ := -Complex.I * (ξ : ℂ) - 1
  let B : ℂ := -Complex.I * (ξ : ℂ) + 1
  have har : A.re < 0 := by simp [A, Complex.mul_re]
  have hbr : 0 < B.re := by simp [B, Complex.mul_re]
  let g : ℝ → ℂ := fun x => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * (laplace x : ℂ)
  have hg : Integrable g := by
    apply (integrable_of_integral_eq_one hpdf.2.2).mono'
    · have hm : Measurable (fun x : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) := by
        fun_prop
      exact (hm.mul laplaceMeas.complex_ofReal).aestronglyMeasurable
    · apply ae_of_all
      intro x
      simp [g, Complex.norm_exp, Complex.mul_re, abs_of_pos (laplacePos x)]
  change (∫ x, g x) = 1 / (A * B) * (-1)
  rw [← integral_add_compl measurableSet_Ioi hg, compl_Ioi]
  have hA : (∫ x in Ioi 0, g x) = ∫ x : ℝ in Ioi 0, Complex.exp (A * (x : ℂ)) / 2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 ≤ x := le_of_lt hx
    simp only [g, laplace, abs_of_nonneg hx', Complex.ofReal_div, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_ofNat, A]
    rw [← mul_div_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hB : (∫ x in Iic 0, g x) = ∫ x : ℝ in Iic 0, Complex.exp (B * (x : ℂ)) / 2 := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    have hx' : x ≤ 0 := hx
    simp only [g, laplace, abs_of_nonpos hx', neg_neg, Complex.ofReal_div, Complex.ofReal_exp,
      Complex.ofReal_ofNat, B]
    rw [← mul_div_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hA, hB, integral_div, integral_div, integral_exp_mul_complex_Ioi har,
    integral_exp_mul_complex_Iic hbr]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  change -1 / A / 2 + 1 / B / 2 = 1 / (A * B) * (-1)
  have ha : A ≠ 0 := fun h => har.ne (by rw [h, Complex.zero_re])
  have hb : B ≠ 0 := fun h => hbr.ne' (by rw [h, Complex.zero_re])
  field_simp [ha,hb]
  dsimp [A,B]
  ring

-- The two intervals have equal length, so the exponential weight cancels in the convolution.
noncomputable def step (x : ℝ) : ℝ :=
  (Ioo (-2 : ℝ) (-1)).indicator (fun _ => 1) x - (Ioo (-1 : ℝ) 0).indicator (fun _ => 1) x

noncomputable def witness (x : ℝ) : ℝ := Real.exp (-x) * step x

lemma stepMeas : Measurable step := by
  unfold step
  exact (measurable_const.indicator measurableSet_Ioo).sub
    (measurable_const.indicator measurableSet_Ioo)

lemma witnessMeas : Measurable witness := by
  unfold witness
  exact (by fun_prop : Measurable (fun x : ℝ => Real.exp (-x))).mul stepMeas

lemma stepIntegral : (∫ x, step x) = 0 := by
  have h (a b : ℝ) : Integrable ((Ioo a b).indicator fun _ : ℝ => (1 : ℝ)) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp : (volume : Measure ℝ) (Ioo a b) ≠ ∞)
  simp only [step, integral_sub (h (-2) (-1)) (h (-1) 0),
    integral_indicator measurableSet_Ioo, setIntegral_const, measureReal_def, Real.volume_Ioo,
    smul_eq_mul, mul_one]
  norm_num

lemma convolutionZero (y : ℝ) (hy : 0 ≤ y) :
    (∫ t, witness t * exponential (y-t)) = 0 := by
  have he (t : ℝ) : witness t * exponential (y-t) = Real.exp (-y) * step t := by
    by_cases ht : t < 0
    · rw [witness, exponentialApply, if_pos (sub_nonneg.mpr (ht.le.trans hy))]
      calc
        _ = (Real.exp (-t) * Real.exp (-(y - t))) * step t := by ring
        _ = _ := by rw [← Real.exp_add, show -t + -(y-t) = -y by ring]
    · have h1 : t ∉ Ioo (-2 : ℝ) (-1) := fun h => ht (h.2.trans (by norm_num))
      have h2 : t ∉ Ioo (-1 : ℝ) 0 := fun h => ht h.2
      simp [witness, step, indicator_of_notMem h1, indicator_of_notMem h2]
  simp_rw [he]
  rw [integral_const_mul, stepIntegral, mul_zero]

lemma weightedInt (hmu : Integrable laplace) : Integrable (fun x => witness x ^ 2 * laplace x) := by
  apply (hmu.const_mul ((Real.exp 2) ^ 2)).mono'
  · exact ((witnessMeas.pow_const 2).mul laplaceMeas).aestronglyMeasurable
  · apply ae_of_all
    intro x
    change ‖witness x ^ 2 * laplace x‖ ≤ Real.exp 2 ^ 2 * laplace x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (laplacePos x).le)]
    apply mul_le_mul_of_nonneg_right _ (laplacePos x).le
    by_cases h1 : x ∈ Ioo (-2 : ℝ) (-1)
    · have h2 : x ∉ Ioo (-1 : ℝ) 0 := fun h => (h.1.trans h1.2).false
      simp only [witness, step, indicator_of_mem h1, indicator_of_notMem h2, sub_zero, mul_one]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [h1.1])) _
    · by_cases h2 : x ∈ Ioo (-1 : ℝ) 0
      · simp only [witness, step, indicator_of_notMem h1, indicator_of_mem h2,
          zero_sub, mul_neg, mul_one, neg_sq]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [h2.1])) _
      · simp [witness, step, indicator_of_notMem h1, indicator_of_notMem h2, sq_nonneg]

lemma weightedNeZero (hmu : Integrable laplace) : (∫ x, witness x ^ 2 * laplace x) ≠ 0 := by
  intro h
  have hAE := (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (sq_nonneg (witness x)) (laplacePos x).le)
      (weightedInt hmu)).mp h
  have hz : (volume : Measure ℝ) (Ioo (-2 : ℝ) (-1)) = 0 := by
    change ∀ᵐ x ∂(volume : Measure ℝ), witness x ^ 2 * laplace x = 0 at hAE
    rw [ae_iff] at hAE
    apply measure_mono_null _ hAE
    intro x hx
    have hn : x ∉ Ioo (-1 : ℝ) 0 := fun h => (h.1.trans hx.2).false
    have hp : witness x ^ 2 * laplace x ≠ 0 := by
      simp only [witness, step, indicator_of_mem hx, indicator_of_notMem hn, sub_zero, mul_one]
      exact mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) (laplacePos x).ne'
    exact hp
  rw [Real.volume_Ioo] at hz
  norm_num at hz

lemma imageZero : (∫ y, (∫ t, witness t * exponential (y-t)) ^ 2 * exponential y) = 0 := by
  have he (y : ℝ) : (∫ t, witness t * exponential (y-t)) ^ 2 * exponential y = 0 := by
    by_cases hy : 0 ≤ y
    · simp [convolutionZero y hy]
    · simp [exponentialApply, if_neg hy]
  simp [he]

-- Convolving a Gamma density with its reflection gives the corresponding bilateral law.
noncomputable def bilateralGamma (a : ℝ) : ℝ → ℝ≥0∞ :=
  lc (gammaPDF a 1) (reflect (gammaPDF a 1))

lemma bilateralGammaMeas (a : ℝ) : Measurable (bilateralGamma a) :=
  measurable_lconvolution _ (gammaMeas a) (reflectMeas (gammaMeas a))

lemma bilateralGammaMass {a : ℝ} (ha : 0 < a) : (∫⁻ x, bilateralGamma a x) = 1 := by
  unfold bilateralGamma
  rw [lcMass (gammaMeas a) (reflectMeas (gammaMeas a))]
  unfold reflect
  rw [lintegral_neg_eq_self, lintegral_gammaPDF_eq_one ha zero_lt_one, mul_one]

lemma bilateralGammaAdd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lc (bilateralGamma a) (bilateralGamma b) =ᵐ[volume] bilateralGamma (a+b) := by
  unfold bilateralGamma
  rw [lcShuffle (gammaMeas a) (reflectMeas (gammaMeas a))
    (gammaMeas b) (reflectMeas (gammaMeas b)), ← reflectLc]
  exact (lcCongr (lcGamma ha hb) (reflectAE (lcGamma ha hb))).eventuallyEq

lemma bilateralGammaOne (x : ℝ) : bilateralGamma 1 x = ENNReal.ofReal (laplace x) := by
  unfold bilateralGamma reflect
  simp only [lconvolution_def, gammaPDF, neg_add_rev, neg_neg]
  rw [← expProductIntegral, ofReal_integral_eq_lintegral_ofReal (expProductInt x)]
  · apply lintegral_congr
    intro y
    rw [show -x + y = y - x by ring]
    change ENNReal.ofReal (exponential y) * ENNReal.ofReal (exponential (y-x)) =
        ENNReal.ofReal (exponential (y-x) * exponential y)
    rw [ENNReal.ofReal_mul ((pdfGamma zero_lt_one).2.1 _), mul_comm]
  · exact ae_of_all _ fun y => mul_nonneg ((pdfGamma zero_lt_one).2.1 _)
      ((pdfGamma zero_lt_one).2.1 _)

lemma pdfLaplace : IsPDF laplace := by
  refine ⟨laplaceMeas, fun x => (laplacePos x).le, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => (laplacePos x).le) laplaceMeas.aestronglyMeasurable]
  simp_rw [← bilateralGammaOne]
  rw [bilateralGammaMass zero_lt_one, ENNReal.toReal_one]

lemma exponentialInfDiv : IsInfDivPDF exponential :=
  infDivOfSemigroup (fun a => gammaPDF a 1) (fun ha hb => lcGamma ha hb) gammaMeas
    (fun ha => lintegral_gammaPDF_eq_one ha zero_lt_one) _ (pdfGamma zero_lt_one) Filter.EventuallyEq.rfl

lemma laplaceInfDiv : IsInfDivPDF laplace :=
  infDivOfSemigroup bilateralGamma (fun ha hb => bilateralGammaAdd ha hb) bilateralGammaMeas
    (fun ha => bilateralGammaMass ha) _ pdfLaplace (ae_of_all _ bilateralGammaOne)

end OMA.Mo471273

open OMA.Mo471273 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471273.main) := by
  intro h
  have hex (ξ : ℝ) : fourierTransform exponential ξ ≠ 0 := by
    rw [exponentialFourier]
    exact div_ne_zero (by norm_num) (fun hz => by
      have hh := congrArg Complex.re hz
      simp [Complex.mul_re] at hh)
  have hlam (ξ : ℝ) : fourierTransform laplace ξ ≠ 0 := by
    rw [laplaceFourier pdfLaplace]
    apply mul_ne_zero _ (by norm_num)
    apply div_ne_zero one_ne_zero
    apply mul_ne_zero <;> intro hz <;>
      have hh := congrArg Complex.re hz <;> simp [Complex.mul_re] at hh
  have hi : Integrable laplace := integrable_of_integral_eq_one pdfLaplace.2.2
  exact weightedNeZero hi
    (h exponential laplace exponential exponentialInfDiv laplaceInfDiv exponentialInfDiv
      expProductIntegral hex hlam hex witness witnessMeas (weightedInt hi) imageZero)
