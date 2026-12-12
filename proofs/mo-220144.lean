import OMAStatements.S_mo_220144
import Mathlib

open OMA.S_mo_220144 MeasureTheory Set

open Filter
open scoped Topology

private theorem kernel_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 / (1 - Real.exp (-t)) - 1/t ∧ 1 / (1 - Real.exp (-t)) - 1/t ≤ 1 := by
  have hd : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  constructor
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le hd (by linarith [Real.add_one_le_exp (-t)])
  · have h : (t + 1) * Real.exp (-t) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      simpa using (div_le_iff₀ (Real.exp_pos t)).mpr
        (show t + 1 ≤ 1 * Real.exp t by simpa using Real.add_one_le_exp t)
    field_simp
    nlinarith

private noncomputable def dpsi (s : ℝ) := deriv (Real.log ∘ Real.Gamma) s

private theorem real_gamma_ok {s : ℝ} (hs : 0 < s) :
    ∀ m : ℕ, s ≠ -m := fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])

private theorem complex_gamma_ok {s : ℝ} (hs : 0 < s) :
    ∀ m : ℕ, (s : ℂ) ≠ -m := by
  simp_rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Ne, Complex.ofReal_inj]
  exact real_gamma_ok hs

private theorem dpsi_digamma {s : ℝ} (hs : 0 < s) :
    Complex.digamma (s : ℂ) = (dpsi s : ℂ) := by
  have h := (Real.differentiableAt_Gamma (real_gamma_ok hs)).hasDerivAt
  have hg : deriv Complex.Gamma (s : ℂ) = Complex.ofReal (deriv Real.Gamma s) := by
    have hc := (Complex.differentiableAt_Gamma _ (complex_gamma_ok hs)).hasDerivAt.comp_ofReal
    simp only [Complex.Gamma_ofReal] at hc
    exact hc.unique h.ofReal_comp
  have hh : dpsi s = deriv Real.Gamma s / Real.Gamma s :=
    (h.log (Real.Gamma_pos_of_pos hs).ne').deriv
  rw [Complex.digamma_def, logDeriv_apply, hg, Complex.Gamma_ofReal, hh, Complex.ofReal_div]

private theorem dpsi_step {s : ℝ} (hs : 0 < s) : dpsi (s+1) = dpsi s + s⁻¹ := by
  apply Complex.ofReal_injective
  rw [← dpsi_digamma (by linarith : 0 < s+1), Complex.ofReal_add, Complex.ofReal_one,
    Complex.digamma_apply_add_one _ (complex_gamma_ok hs), dpsi_digamma hs,
    Complex.ofReal_add, Complex.ofReal_inv]

private theorem dpsi_bounds {s : ℝ} (hs : 0 < s) :
    0 ≤ Real.log s - dpsi s ∧ Real.log s - dpsi s ≤ s⁻¹ := by
  have hp : 0 < s + 1 := by linarith
  have hd : ∀ x ∈ Ioi (0:ℝ), DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x :=
    fun x hx => (Real.differentiableAt_Gamma (real_gamma_ok hx)).log
      (Real.Gamma_pos_of_pos hx).ne'
  have he : slope (Real.log ∘ Real.Gamma) s (s+1) = Real.log s := by
    simp only [slope_def_field, Function.comp_apply, Real.Gamma_add_one hs.ne',
      Real.log_mul hs.ne' (Real.Gamma_pos_of_pos hs).ne']
    ring
  have h₁ : dpsi s ≤ Real.log s :=
    (Real.convexOn_log_Gamma.deriv_le_slope hs hp (by linarith) (hd s hs)).trans_eq he
  have h₂ : Real.log s ≤ dpsi (s+1) :=
    he.symm.trans_le (Real.convexOn_log_Gamma.slope_le_deriv hs hp (by linarith) (hd _ hp))
  rw [dpsi_step hs] at h₂
  constructor <;> linarith

private noncomputable def binKernel (s t : ℝ) :=
  Real.exp (-(s*t)) * (1 / (1 - Real.exp (-t)) - 1/t)

private noncomputable def binInt (s : ℝ) := ∫ t in Ioi (0:ℝ), binKernel s t

private theorem bin_dom (s : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      0 ≤ binKernel s t ∧ binKernel s t ≤ Real.exp (-(s*t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact ⟨mul_nonneg (Real.exp_pos _).le (kernel_bounds ht).1,
    mul_le_of_le_one_right (Real.exp_pos _).le (kernel_bounds ht).2⟩

private theorem bin_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => Real.exp (-(s*t))) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), Real.exp (-(s*t))) = s⁻¹ := by
  constructor
  · simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0
  · simpa [neg_mul] using integral_exp_mul_Ioi (neg_neg_of_pos hs) 0

private theorem binIntegrable {s : ℝ} (hs : 0 < s) : IntegrableOn (binKernel s) (Ioi 0) := by
  refine (bin_exp hs).1.mono' (by unfold binKernel; fun_prop) ?_
  filter_upwards [bin_dom s] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2

private theorem binBounds {s : ℝ} (hs : 0 < s) : 0 ≤ binInt s ∧ binInt s ≤ s⁻¹ := by
  exact ⟨integral_nonneg_of_ae ((bin_dom s).mono fun _ h => h.1),
    (integral_mono_ae (binIntegrable hs) (bin_exp hs).1
      ((bin_dom s).mono fun _ h => h.2)).trans_eq (bin_exp hs).2⟩

private theorem binStep {s : ℝ} (hs : 0 < s) :
    binInt (s+1) = binInt s + (Real.log (s+1) - Real.log s) - s⁻¹ := by
  have hp : 0 < s + 1 := by linarith
  let f := fun t : ℝ => Real.exp (-t)
  let g := fun t : ℝ => t⁻¹ • (f (s*t) - f ((s+1)*t))
  let a := fun t : ℝ => f (s*t) - binKernel s t + binKernel (s+1) t
  have he : a =ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have h₁ : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht'))
    unfold g a f binKernel
    rw [show -((s+1)*t) = -(s*t) + -t by ring, Real.exp_add, smul_eq_mul]
    field_simp
    ring
  have hi : IntegrableOn a (Ioi 0) :=
    ((bin_exp hs).1.sub (binIntegrable hs)).add (binIntegrable hp)
  have hg : IntegrableOn g (Ioi 0) := hi.congr he
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [f] using (hf.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have h := Frullani.integral_Ioi_eq (hf.locallyIntegrable.locallyIntegrableOn _) hs hp h₀
    Real.tendsto_exp_neg_atTop_nhds_zero hg
  change (∫ t in Ioi (0:ℝ), g t) = _ at h
  rw [← integral_congr_ae he, Real.log_div hp.ne' hs.ne', smul_eq_mul, sub_zero, mul_one] at h
  unfold a f at h
  have his : Integrable (fun t => Real.exp (-(s*t)) - binKernel s t) (volume.restrict (Ioi 0)) :=
    (bin_exp hs).1.sub (binIntegrable hs)
  rw [integral_add his (binIntegrable hp),
    integral_sub (bin_exp hs).1 (binIntegrable hs), (bin_exp hs).2] at h
  unfold binInt
  linarith

private theorem digamma_laplace {s : ℝ} (hs : 0 < s) :
    Complex.digamma (s : ℂ) = ((Real.log s - ∫ t in Set.Ioi 0,
      Real.exp (-(s*t)) * (1 / (1 - Real.exp (-t)) - 1/t) : ℝ) : ℂ) := by
  let err := fun x => Real.log x - dpsi x - binInt x
  have step : ∀ x > 0, err (x+1) = err x := by
    intro x hx
    unfold err
    rw [dpsi_step hx, binStep hx]
    ring
  have hper : ∀ n : ℕ, err (s+n) = err s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, step _ (by positivity), ih]
  have he : err s = 0 := by
    by_contra h
    have hp : 0 < |err s| := abs_pos.mpr h
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / |err s|)
    have h₁ : 0 < s + (n : ℝ) := by positivity
    have h₂ : (s+n)⁻¹ < |err s| := by
      rw [← one_div, div_lt_iff₀ h₁, mul_comm]
      exact (div_lt_iff₀ hp).mp (hn.trans (by linarith))
    have h₃ : |err (s+n)| ≤ (s+n)⁻¹ := by
      obtain ⟨h₄,h₅⟩ := binBounds h₁
      obtain ⟨h₆,h₇⟩ := dpsi_bounds h₁
      unfold err
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hper] at h₃
    exact h₂.not_ge h₃
  rw [dpsi_digamma hs]
  apply congrArg Complex.ofReal
  change dpsi s = Real.log s - binInt s
  unfold err at he
  linarith
/-- Reflect the new endpoint convention to Mathlib's positive convolution. -/
private theorem convolutionTerm_succ_eq_posConvolution (p : ℝ) (n : ℕ) :
    convolutionTerm p (n + 1) =
      posConvolution (convolutionTerm p n) digammaKernel (ContinuousLinearMap.mul ℝ ℝ) := by
  funext t
  by_cases ht : 0 < t
  · rw [convolutionTerm, posConvolution, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    change (∫ u in Ioo 0 t, convolutionTerm p n (t - u) * digammaKernel u) =
      ∫ u in 0..t, convolutionTerm p n u * digammaKernel (t - u)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun u : ℝ => convolutionTerm p n u * digammaKernel (t - u)) t
    rw [sub_self, sub_zero] at h
    refine Eq.trans ?_ h
    apply intervalIntegral.integral_congr
    intro u _
    change convolutionTerm p n (t - u) * digammaKernel u =
      convolutionTerm p n (t - u) * digammaKernel (t - (t - u))
    rw [show t - (t - u) = u by ring]
  · rw [convolutionTerm, posConvolution, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    change (∫ u in Ioo 0 t, convolutionTerm p n (t - u) * digammaKernel u) = 0
    rw [Ioo_eq_empty ht, setIntegral_empty]

private theorem measurable_forward {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (posConvolution f g (ContinuousLinearMap.mul ℝ ℝ)) := by
  rw [posConvolution_eq_convolution_indicator f g (ContinuousLinearMap.mul ℝ ℝ) volume]
  have hf' := hf.indicator (measurableSet_Ioi (a := (0 : ℝ)))
  have hg' := hg.indicator (measurableSet_Ioi (a := (0 : ℝ)))
  have hm : Measurable (fun z : ℝ × ℝ =>
      (Ioi (0 : ℝ)).indicator f z.2 * (Ioi (0 : ℝ)).indicator g (z.1 - z.2)) :=
    (hf'.comp measurable_snd).mul (hg'.comp (measurable_fst.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_term (p : ℝ) (n : ℕ) : Measurable (convolutionTerm p n) := by
  induction n with
  | zero => unfold convolutionTerm; fun_prop
  | succ n ih =>
    rw [convolutionTerm_succ_eq_posConvolution]
    exact measurable_forward ih (by unfold digammaKernel; fun_prop)

private theorem term_bounds {p : ℝ} (hp : 0 < p)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ convolutionTerm p n t ∧
      convolutionTerm p n t ≤ t ^ (p + (n : ℝ) - 1) / Real.Gamma (p + n) := by
  induction n generalizing t with
  | zero =>
    simp only [convolutionTerm, Nat.cast_zero, add_zero, le_refl, and_true]
    exact div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos hp).le
  | succ n ih =>
    have hq : 0 < p + (n : ℝ) := by positivity
    have hm : Measurable (fun u : ℝ => convolutionTerm p n u * digammaKernel (t-u)) :=
      (measurable_term p n).mul ((by unfold digammaKernel; fun_prop : Measurable digammaKernel).comp
        (measurable_const.sub measurable_id))
    have hb : IntegrableOn (fun u : ℝ =>
        u ^ (p + (n : ℝ) - 1) / Real.Gamma (p + n)) (Ioo 0 t) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by linarith)).div_const _
    have hpt (u : ℝ) (hu : u ∈ Ioo 0 t) :
        0 ≤ convolutionTerm p n u * digammaKernel (t-u) ∧
          convolutionTerm p n u * digammaKernel (t-u) ≤
            u ^ (p + (n : ℝ) - 1) / Real.Gamma (p + n) := by
      have hk' := hk (t-u) (sub_pos.mpr hu.2)
      have hn := ih hu.1
      exact ⟨mul_nonneg hn.1 hk'.1, (mul_le_of_le_one_right hn.1 hk'.2).trans hn.2⟩
    have hi : IntegrableOn (fun u : ℝ => convolutionTerm p n u * digammaKernel (t-u)) (Ioo 0 t) :=
      hb.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => by
        rw [Real.norm_of_nonneg (hpt u hu).1]
        exact (hpt u hu).2)
    rw [convolutionTerm_succ_eq_posConvolution, posConvolution,
      indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    change 0 ≤ (∫ u in Ioo 0 t, convolutionTerm p n u * digammaKernel (t-u)) ∧ _
    refine ⟨setIntegral_nonneg measurableSet_Ioo (fun u hu => (hpt u hu).1), ?_⟩
    have hle := setIntegral_mono_on hi hb measurableSet_Ioo (fun u hu => (hpt u hu).2)
    refine hle.trans_eq ?_
    rw [integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      integral_rpow (Or.inl (by linarith : -1 < p + (n : ℝ) - 1))]
    simp only [sub_add_cancel, Real.zero_rpow hq.ne', sub_zero, Nat.cast_succ,
      ← add_assoc, add_sub_cancel_right, Real.Gamma_add_one hq.ne']
    rw [div_div]

private theorem term_summable {p : ℝ} (hp : 0 < p)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (p ^ n / (n.factorial : ℝ)) * convolutionTerm p n t) := by
  have hgam (n : ℕ) : p ^ n * Real.Gamma p ≤ Real.Gamma (p + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hq : 0 < p + (n : ℝ) := by positivity
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hq.ne', pow_succ, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right ih hp.le).trans <|
        (mul_comm (Real.Gamma (p + n)) p).le.trans <|
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg n))
            (Real.Gamma_pos_of_pos hq).le
  refine Summable.of_nonneg_of_le ?_ ?_ ((Real.summable_pow_div_factorial t).mul_left
    (t ^ (p - 1) / Real.Gamma p))
  · intro n
    exact mul_nonneg (by positivity) (term_bounds hp hk n ht).1
  · intro n
    have hq : 0 < p + (n : ℝ) := by positivity
    have hd : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
    have hg : 0 < Real.Gamma (p + n) := Real.Gamma_pos_of_pos hq
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left (term_bounds hp hk n ht).2 (by positivity)).trans ?_
    rw [show p + (n : ℝ) - 1 = (p - 1) + n by ring,
      Real.rpow_add ht, Real.rpow_natCast]
    field_simp
    all_goals exact hgam n
private noncomputable def weight (s t : ℝ) : ℝ := Real.exp (-(s*t))

private theorem weight_split (s t u : ℝ) : weight s t = weight s u * weight s (t-u) := by
  rw [weight, weight, weight, ← Real.exp_add]
  congr 1
  ring

private theorem laplace_base {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (fun t => weight s t * convolutionTerm p 0 t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), weight s t * convolutionTerm p 0 t) = s ^ (-p) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := p - 1) (p := 1) (b := s) (by linarith) zero_lt_one hs
  constructor
  · simpa [IntegrableOn, convolutionTerm, weight, Real.rpow_one, neg_mul, div_eq_mul_inv, mul_left_comm,
      mul_comm, mul_assoc] using h.div_const (Real.Gamma p)
  · simp only [convolutionTerm, weight, ← mul_div_assoc, integral_div]
    have hform := integral_rpow_mul_exp_neg_mul_rpow
      (q := p - 1) (p := 1) (b := s) zero_lt_one (by linarith) hs
    simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hform
    rw [show (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * x ^ (p - 1)) =
        ∫ x in Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-s * x) by simp [mul_comm],
      hform, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hp).ne']

private theorem laplace_terms {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun t => weight s t * convolutionTerm p n t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), weight s t * convolutionTerm p n t) =
      s ^ (-p) * (∫ t in Ioi (0 : ℝ), weight s t * digammaKernel t) ^ n := by
  induction n with
  | zero => simpa using laplace_base hp hs
  | succ n ih =>
    let f : ℝ → ℝ := fun t => weight s t * convolutionTerm p n t
    let g : ℝ → ℝ := fun t => weight s t * digammaKernel t
    let L := ContinuousLinearMap.mul ℝ ℝ
    have hgi : IntegrableOn g (Ioi 0) := binIntegrable hs
    have h' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        weight s t * convolutionTerm p (n+1) t =
          ∫ u in 0..t, f u * g (t-u) := by
      rw [convolutionTerm_succ_eq_posConvolution, posConvolution, indicator_of_mem ht,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      change weight s t * (convolutionTerm p n u * digammaKernel (t-u)) = _
      dsimp [f,g]
      rw [weight_split s t u]
      ring
    have hpos (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        weight s t * convolutionTerm p (n+1) t = posConvolution f g L volume t := by
      simpa only [posConvolution, indicator_of_mem ht, L, ContinuousLinearMap.mul_apply'] using h' t ht
    constructor
    · exact (integrableOn_congr_fun hpos measurableSet_Ioi).mpr
        (integrable_posConvolution ih.1 hgi L).integrableOn
    · rw [setIntegral_congr_fun measurableSet_Ioi h']
      change (∫ x in Ioi (0 : ℝ), ∫ u in 0..x, L (f u) (g (x-u))) = _
      rw [integral_posConvolution ih.1 hgi L]
      change (∫ x in Ioi (0 : ℝ), weight s x * convolutionTerm p n x) *
        (∫ x in Ioi (0 : ℝ), weight s x * digammaKernel x) = _
      rw [ih.2, pow_succ, mul_assoc]

private noncomputable def laplaceDensity (p t : ℝ) : ℝ :=
  ∑' n : ℕ, (p ^ n / (n.factorial : ℝ)) * convolutionTerm p n t

private theorem measurable_laplaceDensity (p : ℝ) : Measurable (laplaceDensity p) :=
  Measurable.tsum fun n => measurable_const.mul (measurable_term p n)

private theorem laplace_sum {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1) :
    IntegrableOn (fun t => weight s t * laplaceDensity p t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), weight s t * laplaceDensity p t) =
      s ^ (-p) * Real.exp (p * ∫ t in Ioi (0 : ℝ), weight s t * digammaKernel t) := by
  let L : ℝ := ∫ t in Ioi (0 : ℝ), weight s t * digammaKernel t
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (n : ℕ) (t : ℝ) : ℝ := (p ^ n / (n.factorial : ℝ)) * (weight s t * convolutionTerm p n t)
  have hm (n : ℕ) : Measurable (F n) := by
    have hw : Measurable (weight s) := by unfold weight; fun_prop
    exact measurable_const.mul (hw.mul (measurable_term p n))
  have ht (n : ℕ) := laplace_terms hp hs n
  have hFi (n : ℕ) : Integrable (F n) μ := (ht n).1.const_mul _
  have hF (n : ℕ) : (∫ t, F n t ∂μ) = s ^ (-p) * ((p * L) ^ n / (n.factorial : ℝ)) := by
    rw [show (∫ t, F n t ∂μ) = (p ^ n / (n.factorial : ℝ)) *
        ∫ t in Ioi (0 : ℝ), weight s t * convolutionTerm p n t from integral_const_mul _ _,
      (ht n).2, mul_pow]
    change p ^ n / (n.factorial : ℝ) * (s ^ (-p) * L ^ n) = _
    ring
  have hF_nonneg (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) (n : ℕ) : 0 ≤ F n t :=
    mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (term_bounds hp hk n ht).1)
  have hFsum (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : Summable (fun n => F n t) := by
    simpa [F, mul_left_comm, mul_comm, mul_assoc] using (term_summable hp hk ht).mul_left (weight s t)
  have hcoef : Summable (fun n ↦ ∫ t, F n t ∂μ) := by
    simp_rw [hF]
    exact (Real.summable_pow_div_factorial _).mul_left _
  have hFae (n : ℕ) : ∀ᵐ t ∂μ, 0 ≤ F n t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hF_nonneg t ht n
  have hnorm (n : ℕ) : (∫ t, ‖F n t‖ ∂μ) = ∫ t, F n t ∂μ :=
    integral_congr_ae ((hFae n).mono fun t ht => Real.norm_of_nonneg ht)
  have hFsummable : Summable (fun n ↦ ∫ t, ‖F n t‖ ∂μ) := by simpa only [hnorm] using hcoef
  have hsumEq (t : ℝ) : weight s t * laplaceDensity p t = ∑' n, F n t := by
    unfold laplaceDensity
    rw [← tsum_mul_left]
    congr 1
    funext n
    dsimp [F]
    ring
  have hsumInt : Integrable (fun t => ∑' n, F n t) μ := by
    have ha : ∀ᵐ t ∂μ, 0 ≤ ∑' n, F n t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => tsum_nonneg (hF_nonneg t ht)
    have hmeas : AEStronglyMeasurable (fun t => ∑' n, F n t) μ :=
      (Measurable.tsum hm).aestronglyMeasurable
    apply (lintegral_ofReal_ne_top_iff_integrable hmeas ha).mp
    calc
      (∫⁻ t, ENNReal.ofReal (∑' n, F n t) ∂μ) =
          ∫⁻ t, ∑' n, ENNReal.ofReal (F n t) ∂μ := by
        apply lintegral_congr_ae
        exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
          ENNReal.ofReal_tsum_of_nonneg (hF_nonneg t ht) (hFsum t ht)
      _ = ∑' n, ENNReal.ofReal (∫ t, F n t ∂μ) := by
        rw [lintegral_tsum (fun n => (hm n).ennreal_ofReal.aemeasurable)]
        congr 1
        funext n
        exact (ofReal_integral_eq_lintegral_ofReal (hFi n) (hFae n)).symm
      _ ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n => integral_nonneg_of_ae (hFae n)) hcoef]
        exact ENNReal.ofReal_ne_top
  constructor
  · simpa only [IntegrableOn, hsumEq] using hsumInt
  · simp only [hsumEq]
    change (∫ t, ∑' n, F n t ∂μ) = s ^ (-p) * Real.exp (p * L)
    rw [← integral_tsum_of_summable_integral_norm hFi hFsummable]
    simp_rw [hF]
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
open Filter
open scoped Topology

private noncomputable def complexLaplace (p : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * (laplaceDensity p t : ℂ)

private theorem density_nonneg {p : ℝ} (hp : 0 < p)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1) {t : ℝ} (ht : 0 < t) :
    0 ≤ laplaceDensity p t :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (term_bounds hp hk n ht).1

private theorem complex_integrable {p : ℝ} (hp : 0 < p)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * (laplaceDensity p t : ℂ)) (Ioi 0) := by
  have hM : Measurable (fun t : ℝ => Complex.exp (-(s * t)) * (laplaceDensity p t : ℂ)) :=
    (by fun_prop : Measurable (fun t : ℝ => Complex.exp (-(s * t)))).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_laplaceDensity p))
  exact (laplace_sum hp hs hk).1.mono' hM.aestronglyMeasurable <|
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      simp [Complex.norm_exp, Complex.mul_re, weight, abs_of_nonneg
        (density_nonneg hp hk ht)]

private theorem complex_differentiable {p : ℝ} (hp : 0 < p)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (complexLaplace p) s := by
  let F (z : ℂ) (t : ℝ) := Complex.exp (-(z * t)) * (laplaceDensity p t : ℂ)
  let F' (z : ℂ) (t : ℝ) := Complex.exp (-(z * t)) * (-(t : ℂ)) * (laplaceDensity p t : ℂ)
  let c : ℝ := s.re / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : IntegrableOn (fun t => c⁻¹ * (weight c t * laplaceDensity p t)) (Ioi 0) :=
    (laplace_sum hp hc hk).1.const_mul _
  have hM (z : ℂ) : Measurable (F z) :=
    (by fun_prop : Measurable (fun t : ℝ => Complex.exp (-(z * t)))).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_laplaceDensity p))
  have hM' : Measurable (F' s) :=
    ((by fun_prop : Measurable (fun t : ℝ => Complex.exp (-(s * t)))).mul
      (by fun_prop : Measurable (fun t : ℝ => -(t : ℂ)))).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_laplaceDensity p))
  have hbd : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ Metric.ball s (s.re/2),
      ‖F' z t‖ ≤ c⁻¹ * (weight c t * laplaceDensity p t) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz => ?_
    have ht0 : 0 < t := ht
    have hr : s.re / 2 ≤ z.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h := (Complex.re_le_norm (s-z)).trans_lt (by rwa [norm_sub_rev])
      rw [Complex.sub_re] at h
      linarith
    have hw : weight z.re t ≤ weight (2*c) t := by
      apply Real.exp_le_exp.mpr
      have hcr : 2*c ≤ z.re := by dsimp [c]; linarith
      nlinarith
    have ht' : t * weight c t ≤ c⁻¹ := by
      have hh := Real.mul_exp_neg_le_exp_neg_one (c*t)
      have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      change t * Real.exp (-(c*t)) ≤ c⁻¹
      rw [← one_div, le_div_iff₀ hc]
      simpa [mul_comm, mul_assoc, mul_left_comm] using hh.trans h1
    have hp0 := density_nonneg hp hk ht0
    have hmul : weight (2*c) t = weight c t * weight c t := by
      unfold weight
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      ‖F' z t‖ = weight z.re t * t * laplaceDensity p t := by
        simp [F', Complex.norm_exp, Complex.mul_re, weight,
          abs_of_pos ht0, abs_of_nonneg hp0]
      _ ≤ weight (2*c) t * t * laplaceDensity p t := by gcongr
      _ = (t * weight c t) * (weight c t * laplaceDensity p t) := by rw [hmul]; ring
      _ ≤ c⁻¹ * (weight c t * laplaceDensity p t) :=
        mul_le_mul_of_nonneg_right ht' (mul_nonneg (Real.exp_pos _).le hp0)
  have hd : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ Metric.ball s (s.re/2),
      HasDerivAt (F · t) (F' z t) z := by
    refine Eventually.of_forall fun t z _ => ?_
    have h := ((hasDerivAt_id z).mul_const (t : ℂ)).neg.cexp.mul_const (laplaceDensity p t : ℂ)
    simpa [F,F'] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds _ (by positivity : 0 < s.re/2))
    (Eventually.of_forall fun z => (hM z).aestronglyMeasurable)
    (complex_integrable hp hk hs) hM'.aestronglyMeasurable hbd hB hd).2.differentiableAt

private theorem complexLaplace_real {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1)
    (hbin : Complex.digamma (s : ℂ) =
      (Real.log s - ∫ t in Ioi (0 : ℝ), weight s t * digammaKernel t : ℝ)) :
    complexLaplace p (s : ℂ) = Complex.exp (-(p : ℂ) * Complex.digamma (s : ℂ)) := by
  rw [complexLaplace, hbin]
  have hc : (fun t : ℝ => Complex.exp (-((s : ℂ) * t)) * (laplaceDensity p t : ℂ)) =
      (fun t : ℝ => ((weight s t * laplaceDensity p t : ℝ) : ℂ)) := by
    funext t
    simp [weight, Complex.ofReal_exp]
  rw [hc, integral_complex_ofReal, (laplace_sum hp hs hk).2,
    ← Complex.ofReal_neg p, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_inj]
  rw [Real.rpow_def_of_pos hs, ← Real.exp_add]
  congr 1
  ring

private theorem complexLaplace_eval {p : ℝ} (hp : 0 < p)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1)
    (hbin : ∀ (s : ℝ), 0 < s → Complex.digamma (s : ℂ) =
      (Real.log s - ∫ t in Ioi (0 : ℝ), weight s t * digammaKernel t : ℝ))
    {s : ℂ} (hs : 0 < s.re) :
    complexLaplace p s = Complex.exp (-(p : ℂ) * Complex.digamma s) := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected U :=
    (convex_halfSpace_gt (f := Complex.re) Complex.reCLM.isLinear 0).isPreconnected
  have hL : AnalyticOnNhd ℂ (complexLaplace p) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    exact (complex_differentiable hp hk hz).differentiableWithinAt
  have hgamma : AnalyticOnNhd ℂ Complex.Gamma U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    apply (Complex.differentiableAt_Gamma z (fun n hn => ?_)).differentiableWithinAt
    have he := congrArg Complex.re hn
    change 0 < z.re at hz
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR : AnalyticOnNhd ℂ (fun z => Complex.exp (-(p : ℂ) * Complex.digamma z)) U := by
    intro z hz
    apply AnalyticAt.cexp
    apply analyticAt_const.mul
    rw [Complex.digamma_def, logDeriv]
    exact (hgamma z hz).deriv.div (hgamma z hz) (Complex.Gamma_ne_zero_of_re_pos hz)
  let a (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa [a] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcl : (1 : ℂ) ∈ closure
      ({z | complexLaplace p z = Complex.exp (-(p : ℂ) * Complex.digamma z)} \ {(1 : ℂ)}) := by
    apply mem_closure_of_tendsto (Complex.continuous_ofReal.continuousAt.tendsto.comp ha)
    refine Eventually.of_forall fun n => ⟨complexLaplace_real hp (by positivity : 0 < a n) hk
      (hbin _ (by positivity : 0 < a n)), ?_⟩
    change (a n : ℂ) ∉ ({1} : Set ℂ)
    rw [mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
    exact (lt_add_of_pos_right (1 : ℝ) (by positivity : 0 < 1 / ((n : ℝ) + 1))).ne'
  exact hL.eqOn_of_preconnected_of_mem_closure hR hc (by simp [U]) hcl hs
private theorem expNeg_image : (fun t : ℝ => Real.exp (-t)) '' univ = Ioi 0 := by
  change (Real.exp ∘ Neg.neg) '' univ = _
  rw [image_comp, image_univ_of_surjective neg_surjective, image_univ, Real.range_exp]

private theorem expNeg_injOn : univ.InjOn (fun t : ℝ => Real.exp (-t)) :=
  (Real.exp_injective.comp neg_injective).injOn

private theorem expNeg_hasDeriv :
    ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun t : ℝ => Real.exp (-t))
      (-(Real.exp (-t))) univ t := by
  intro t _
  simpa only [Function.comp_def, mul_neg_one] using
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).hasDerivWithinAt (s := univ)

-- The exponential change of variables used in Mathlib's Mellin inversion theorem.
private theorem mellin_exp_weight (t : ℝ) (s : ℂ) (z : ℂ) :
    Real.exp (-t) • ((Real.exp (-t) : ℂ) ^ (s-1) • z) =
      Complex.exp (-(s * t)) * z := by
  calc
    _ = (((Real.exp (-t) : ℂ) ^ (1 : ℂ)) * (Real.exp (-t) : ℂ) ^ (s-1)) * z := by
      simp [smul_eq_mul, mul_assoc]
    _ = ((Real.exp (-t) : ℂ) ^ s) * z := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),
        show (1 : ℂ) + (s - 1) = s by ring]
    _ = _ := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg)]
      congr 2
      ring

private theorem exp_inverseMellin (p t : ℝ) :
    inverseMellin p (Real.exp (-t)) = (Ioi (0 : ℝ)).indicator (laplaceDensity p) t := by
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · have he : 0 < Real.exp (-t) ∧ Real.exp (-t) < 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
    rw [inverseMellin, if_pos he, indicator_of_mem ht, Real.log_exp, neg_neg]
    rfl
  · have he : ¬(0 < Real.exp (-t) ∧ Real.exp (-t) < 1) := by
      rintro ⟨_, h⟩
      apply ht
      exact neg_lt_zero.mp (Real.exp_lt_one_iff.mp h)
    rw [inverseMellin, if_neg he, indicator_of_notMem ht]

private theorem mellin_jac (p : ℝ) (s : ℂ) (t : ℝ) :
    |-(Real.exp (-t))| • ((Real.exp (-t) : ℂ) ^ (s-1) •
        (inverseMellin p (Real.exp (-t)) : ℂ)) =
      (Ioi (0 : ℝ)).indicator
        (fun t : ℝ => Complex.exp (-(s * t)) * (laplaceDensity p t : ℂ)) t := by
  rw [abs_neg, abs_of_pos (Real.exp_pos _), mellin_exp_weight, exp_inverseMellin]
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem ht, indicator_of_mem ht]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, Complex.ofReal_zero, mul_zero]

private theorem density_hasMellin {p : ℝ} (hp : 0 < p)
    (hk : ∀ t > 0, 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1)
    (hbin : ∀ (s : ℝ), 0 < s → Complex.digamma (s : ℂ) =
      (Real.log s - ∫ t in Ioi (0 : ℝ), weight s t * digammaKernel t : ℝ))
    {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x : ℝ => (inverseMellin p x : ℂ)) s
      (Complex.exp (-(p : ℂ) * Complex.digamma s)) := by
  constructor
  · unfold MellinConvergent
    rw [← expNeg_image, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ expNeg_hasDeriv expNeg_injOn]
    simp_rw [mellin_jac]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (complex_integrable hp hk hs)).integrableOn
  · unfold mellin
    rw [← expNeg_image, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      expNeg_hasDeriv expNeg_injOn]
    simp_rw [mellin_jac, setIntegral_univ, integral_indicator measurableSet_Ioi]
    exact complexLaplace_eval hp hk hbin hs

theorem OMA.solution : type_of% @OMA.S_mo_220144.main := by
  intro p hp
  have hk (t : ℝ) (ht : 0 < t) : 0 ≤ digammaKernel t ∧ digammaKernel t ≤ 1 :=
    kernel_bounds ht
  refine ⟨fun _ ht => term_summable hp hk ht, ?_, fun s hs => ?_⟩
  · intro x
    unfold inverseMellin
    split_ifs with hx
    · exact density_nonneg hp hk (neg_pos.mpr (Real.log_neg hx.1 hx.2))
    · exact le_rfl
  · exact density_hasMellin hp hk (fun _ h => digamma_laplace h) hs
