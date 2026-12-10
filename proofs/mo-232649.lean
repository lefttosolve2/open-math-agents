import OMAStatements.S_mo_232649

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate Topology ComplexInnerProductSpace

open OMA.S_mo_232649

namespace C3Walk

abbrev q0 := AddCircle (1 : ℝ)

instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable abbrev haar : Measure q0 := AddCircle.haarAddCircle

noncomputable def cf (ρ : Measure ℤ) (t : q0) : ℂ :=
  ∫ k, fourier k t ∂ρ

theorem qo (k : ℤ) (t : q0) : ‖fourier k t‖ = 1 :=
  Circle.norm_coe _

theorem ql (ρ : Measure ℤ) [IsFiniteMeasure ρ] (t : q0) :
    Integrable (fun k => fourier k t) ρ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun k => (qo k t).le)

theorem qx (ρ : Measure ℤ) [IsProbabilityMeasure ρ] (t : q0) :
    ‖cf ρ t‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [qo]
  simp

theorem qb : Measurable (fun p : ℤ × q0 => fourier p.1 p.2) := by
  have hc : Continuous (fun p : ℤ × q0 => fourier p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr (fun k => (fourier k).continuous)
  exact hc.measurable

theorem qi (ρ : Measure ℤ) [IsFiniteMeasure ρ] : Measurable (cf ρ) :=
  qb.stronglyMeasurable.integral_prod_left'.measurable

theorem cfConv (μ ν : Measure ℤ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : q0) : cf (μ.conv ν) t = cf μ t * cf ν t := by
  unfold cf Measure.conv
  rw [integral_map (by fun_prop) (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [fourier_add]
  exact integral_prod_mul (fun k => fourier k t) (fun k => fourier k t)

theorem q8 (ρ : Measure ℤ) [IsProbabilityMeasure ρ] (n : ℕ) :
    IsProbabilityMeasure (walkLaw ρ n) := by
  induction n with
  | zero => unfold walkLaw; infer_instance
  | succ n ih => unfold walkLaw; infer_instance

theorem cfWalk (ρ : Measure ℤ) [IsProbabilityMeasure ρ] (n : ℕ) (t : q0) :
    cf (walkLaw ρ n) t = cf ρ t ^ n := by
  induction n with
  | zero => simp [cf, walkLaw]
  | succ n ih =>
    have := q8 ρ n
    rw [walkLaw, cfConv, ih, pow_succ]

theorem qs (k : ℤ) :
    (∫ t, fourier k t ∂haar) = ({0} : Set ℤ).indicator (fun _ => (1 : ℂ)) k := by
  by_cases hk : k = 0
  · subst k
    simp
  · rw [Set.indicator_of_notMem (by simpa using hk)]
    exact integral_eq_zero_of_add_right_eq_neg (μ := haar)
      (fourier_add_half_inv_index hk (by norm_num : (0 : ℝ) < 1))

theorem qy (ρ : Measure ℤ) [IsProbabilityMeasure ρ] :
    (∫ t, cf ρ t ∂haar) = (ρ.real {0} : ℂ) := by
  let f (p : ℤ × q0) := fourier p.1 p.2
  have hi : Integrable f (ρ.prod haar) :=
    (integrable_const (1 : ℝ)).mono' qb.aestronglyMeasurable
      (Eventually.of_forall fun p => (qo p.1 p.2).le)
  rw [show (∫ t, cf ρ t ∂haar) = ∫ t, ∫ k, f (k, t) ∂ρ ∂haar from rfl,
    ← integral_prod_symm f hi, integral_prod f hi]
  simp_rw [f, qs]
  rw [integral_indicator (measurableSet_singleton _), setIntegral_const, Complex.real_smul, mul_one]

theorem qc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : q0 → E) : (∫ x, f x ∂haar) = ∫ t in Ioc (0 : ℝ) 1, f (t : q0) := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage 1 0 f]
  simp

noncomputable def q3 (x : q0) : ℂ :=
  if ((AddCircle.equivIoc 1 0 x : Ioc (0 : ℝ) (0 + 1)) : ℝ) ≤ 1 / 2 then 1 else 0

theorem qk : Measurable q3 := by
  have h : Measurable (fun x : q0 =>
    ((AddCircle.equivIoc 1 0 x : Ioc (0 : ℝ) (0 + 1)) : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  exact Measurable.ite (h measurableSet_Iic) measurable_const measurable_const

theorem qn {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    q3 (x : q0) = if x ≤ 1 / 2 then 1 else 0 := by
  have hx' : x ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hx
  simp [q3, AddCircle.equivIoc_coe_eq hx']

theorem qd (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    (∫ x, conj (q3 x) * q3 (x + (t : q0)) ∂haar) = ((1 / 2 - t : ℝ) : ℂ) := by
  classical
  rw [qc]
  let U := Ioc (0 : ℝ) (1 / 2 - t)
  have hU : MeasurableSet U := measurableSet_Ioc
  have hsub : U ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right (by linarith)
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, U.indicator (fun _ => (1 : ℂ)) x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change conj (q3 (x : q0)) * q3 ((x : q0) + (t : q0)) =
        U.indicator (fun _ => (1 : ℂ)) x
      rw [qn hx]
      by_cases h : x ≤ 1 / 2
      · have hxt : x + t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
        rw [← AddCircle.coe_add, qn hxt]
        have hmem : x ∈ U ↔ x + t ≤ 1 / 2 := by
          change (0 < x ∧ x ≤ 1 / 2 - t) ↔ _
          constructor
          · rintro ⟨_, he⟩; linarith
          · intro he; exact ⟨hx.1, by linarith⟩
        rw [if_pos h]
        simp [Set.indicator, hmem]
      · have hout : x ∉ U := fun h' => h (by linarith [h'.2])
        rw [if_neg h]
        simp [hout]
    _ = ∫ x in U, (1 : ℂ) := by
      rw [integral_indicator hU, Measure.restrict_restrict hU, inter_eq_left.mpr hsub]
    _ = _ := by
      rw [setIntegral_const, Complex.real_smul, mul_one, measureReal_def]
      change ((volume (Ioc (0 : ℝ) (1 / 2 - t))).toReal : ℂ) = _
      rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁)]

theorem qa : MemLp q3 2 haar :=
  MemLp.of_bound qk.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by unfold q3; split <;> simp)

noncomputable def q2 : Lp ℂ 2 haar := qa.toLp q3

theorem q9 : (q2 : q0 → ℂ) =ᵐ[haar] q3 :=
  qa.coeFn_toLp

theorem qw :
    (∫ x, ‖q2 x‖ ^ 2 ∂haar) = (1 / 2 : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ x, conj (q3 x) * q3 (x + (0 : ℝ)) ∂haar := by
      apply integral_congr_ae
      filter_upwards [q9] with x hx
      rw [hx]
      simp only [AddCircle.coe_zero, add_zero]
      unfold q3
      split <;> simp
    _ = _ := by simpa using qd 0 le_rfl (by norm_num)

noncomputable def q7 (k : ℤ) : ℝ := 2 * ‖fourierCoeff q2 k‖ ^ 2

theorem qg (k : ℤ) : 0 ≤ q7 k := by unfold q7; positivity

theorem qq : HasSum q7 1 := by
  have h := HasSum.const_smul (2 : ℝ) (hasSum_sq_fourierCoeff q2)
  rw [qw] at h
  change HasSum (fun k => 2 * ‖fourierCoeff q2 k‖ ^ 2) 1
  simpa only [smul_eq_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using h

noncomputable def qm : PMF ℤ :=
  ⟨fun k => ENNReal.ofReal (q7 k), ENNReal.summable.hasSum.trans_eq (by
    rw [← ENNReal.ofReal_tsum_of_nonneg qg qq.summable, qq.tsum_eq]
    simp)⟩

theorem qu (t : q0) :
    cf qm.toMeasure t = ∑' k, (q7 k : ℂ) * fourier k t := by
  unfold cf
  rw [PMF.integral_eq_tsum _ _ (ql _ _)]
  refine tsum_congr fun k => ?_
  change (ENNReal.ofReal (q7 k)).toReal • fourier k t = _
  rw [Complex.real_smul, ENNReal.toReal_ofReal (qg k)]

theorem qj (t : q0) (k : ℤ) :
    fourierCoeff (fun x => q3 (x + t)) k = fourier k t * fourierCoeff q3 k := by
  simp only [fourierCoeff, smul_eq_mul]
  rw [← integral_const_mul]
  have ht (x : q0) : fourier k t * fourier (-k) (x + t) = fourier (-k) x := by
    rw [show fourier (-k) (x + t) = fourier (-k) x * fourier (-k) t by
      simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]]
    rw [mul_left_comm, ← fourier_add]
    simp
  rw [← integral_add_right_eq_self (fun x => fourier k t * (fourier (-k) x * q3 x)) t]
  simp_rw [← mul_assoc, ht]

theorem qp (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) :
    cf qm.toMeasure (t : q0) = ((1 - 2 * t : ℝ) : ℂ) := by
  let x : q0 := t
  let v (y : q0) := q3 (y + x)
  have hv : MemLp v 2 haar :=
    qa.comp_measurePreserving (measurePreserving_add_right haar x)
  let V := hv.toLp v
  have hV (k : ℤ) : fourierCoeff V k = fourier k x * fourierCoeff q2 k := by
    rw [fourierCoeff_congr_ae hv.coeFn_toLp, fourierCoeff_congr_ae q9]
    exact qj x k
  have hInner : ⟪q2, V⟫ = ((1 / 2 - t : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (qd t ht₀ ht₁)
    filter_upwards [q9, hv.coeFn_toLp] with y hy hy'
    have hy'' : V y = v y := hy'
    change V y * conj (q2 y) = _
    rw [hy, hy'']
    exact mul_comm _ _
  have hc (k : ℤ) : ⟪q2, fourierBasis k⟫ * ⟪fourierBasis k, V⟫ =
      (‖fourierCoeff q2 k‖ ^ 2 : ℝ) * fourier k x := by
    rw [← inner_conj_symm q2 (fourierBasis k), ← HilbertBasis.repr_apply_apply,
      ← HilbertBasis.repr_apply_apply, fourierBasis_repr, fourierBasis_repr, hV]
    calc
      _ = (conj (fourierCoeff q2 k) * fourierCoeff q2 k) * fourier k x := by
        change conj (fourierCoeff q2 k) * (fourier k x * fourierCoeff q2 k) = _
        ring
      _ = _ := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [qu]
  change (∑' k, (q7 k : ℂ) * fourier k x) = _
  have hcoef (k : ℤ) : (q7 k : ℂ) * fourier k x =
      2 * (⟪q2, fourierBasis k⟫ * ⟪fourierBasis k, V⟫) := by
    rw [hc, q7, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  simp_rw [hcoef]
  rw [tsum_mul_left, HilbertBasis.tsum_inner_mul_inner, hInner]
  push_cast
  ring

theorem qf (μ ν : Measure ℤ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) : IsProbabilityMeasure (mixture α μ ν) := by
  constructor
  simp only [mixture, Measure.add_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hα (sub_nonneg.mpr hα₁)]
  simp

theorem qr (μ ν : Measure ℤ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (t : q0) :
    cf (mixture α μ ν) t = (α : ℂ) * cf μ t + ((1 - α : ℝ) : ℂ) * cf ν t := by
  unfold cf mixture
  rw [integral_add_measure ((ql μ t).smul_measure ENNReal.ofReal_ne_top)
    ((ql ν t).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal, hα, sub_nonneg.mpr hα₁, Complex.real_smul]

theorem qv (k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - fourier k (t : q0)‖ ≤ 2 * Real.pi * |(k : ℝ)| * t := by
  rw [norm_sub_rev, fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  let u : ℝ := 2 * Real.pi * k * t
  have hphase : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ)) =
      Complex.I * (u : ℂ) := by
    simp [u]
    ring
  rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |Real.sin (u / 2)| ≤ 2 * |u / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by
      simp [u, abs_mul, abs_div, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg ht]
      ring

theorem qh (ν : Measure ℤ) [IsProbabilityMeasure ν] (s : Finset ℤ)
    (hs : ∀ᵐ k ∂ν, k ∈ s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t → ‖1 - cf ν (t : q0)‖ ≤ L * t := by
  let M : ℝ := ∑ k ∈ s, |(k : ℝ)|
  let L : ℝ := 2 * Real.pi * M
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨L, by positivity, ?_⟩
  intro t ht
  have hh : (1 : ℂ) - cf ν (t : q0) =
      ∫ k, (1 : ℂ) - fourier k (t : q0) ∂ν := by
    rw [integral_sub (integrable_const 1) (ql ν _)]
    simp [cf]
  rw [hh]
  have hb : ∀ᵐ k ∂ν, ‖(1 : ℂ) - fourier k (t : q0)‖ ≤ L * t := by
    filter_upwards [hs] with k hk
    have hM : |(k : ℝ)| ≤ M :=
      Finset.single_le_sum (f := fun j : ℤ => |(j : ℝ)|) (fun _ _ => abs_nonneg _) hk
    exact (qv k ht).trans (by dsimp [L]; gcongr)
  simpa using norm_integral_le_of_norm_le_const hb

noncomputable def q1 (ρ : Measure ℤ) (r : ℝ) (t : q0) : ℂ :=
  1 - (r : ℂ) * cf ρ t

theorem qe (ρ : Measure ℤ) (r : ℝ) (t : q0) :
    (q1 ρ r t).re = 1 - r + r * (1 - cf ρ t).re := by
  simp [q1, Complex.mul_re]
  ring

theorem q4 (ρ : Measure ℤ) [IsProbabilityMeasure ρ] {r : ℝ}
    (hr : 0 ≤ r) (t : q0) : 1 - r ≤ (q1 ρ r t).re := by
  have h := (Complex.re_le_norm (cf ρ t)).trans (qx ρ t)
  rw [qe]
  simp only [Complex.sub_re, Complex.one_re]
  nlinarith

theorem q5 (ρ : Measure ℤ) [IsProbabilityMeasure ρ] {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) :
    Integrable (fun t => (q1 ρ r t)⁻¹) haar := by
  have hm : Measurable (fun t => (q1 ρ r t)⁻¹) :=
    (measurable_const.sub (measurable_const.mul (qi ρ))).inv
  refine (integrable_const ((1 - r)⁻¹)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_inv]
  exact inv_anti₀ (sub_pos.mpr hr₁)
    ((q4 ρ hr t).trans (Complex.re_le_norm _))

theorem qt (ρ : Measure ℤ) [IsProbabilityMeasure ρ] {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun n => r ^ n * (walkLaw ρ n).real {0})
      (∫ t, ((q1 ρ r t)⁻¹).re ∂haar) := by
  let F (n : ℕ) (t : q0) := ((r : ℂ) * cf ρ t) ^ n
  have hmeas (n : ℕ) : Measurable (F n) :=
    (measurable_const.mul (qi ρ)).pow_const n
  have hb (n : ℕ) (t : q0) : ‖F n t‖ ≤ r ^ n := by
    simp only [F, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (qx ρ t) hr).trans_eq (mul_one _)) n
  have hInt (n : ℕ) : Integrable (F n) haar :=
    (integrable_const (r ^ n)).mono' (hmeas n).aestronglyMeasurable
      (Eventually.of_forall (hb n))
  have hS : Summable (fun n => ∫ t, ‖F n t‖ ∂haar) := by
    apply (summable_geometric_of_lt_one hr hr₁).of_nonneg_of_le
      (fun n => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    calc
      _ ≤ ∫ _ : q0, r ^ n ∂haar := integral_mono (hInt n).norm (integrable_const _) (hb n)
      _ = _ := by simp
  have hterm (n : ℕ) : (∫ t, F n t ∂haar) = ((r ^ n * (walkLaw ρ n).real {0} : ℝ) : ℂ) := by
    have := q8 ρ n
    simp only [F, mul_pow, integral_const_mul, ← cfWalk, qy]
    push_cast
    rfl
  have hpoint (t : q0) : (∑' n, F n t) = (q1 ρ r t)⁻¹ := by
    have hbt : ‖(r : ℂ) * cf ρ t‖ ≤ r := by simpa only [F, pow_one] using hb 1 t
    exact (hasSum_geometric_of_norm_lt_one (hbt.trans_lt hr₁)).tsum_eq
  have hGe := hasSum_integral_of_summable_integral_norm hInt hS
  simp_rw [hterm, hpoint] at hGe
  have hInv := q5 ρ hr hr₁
  have hGeRe := Complex.reCLM.hasSum hGe
  have he : (∫ t, ((q1 ρ r t)⁻¹).re ∂haar) =
      (∫ t, (q1 ρ r t)⁻¹ ∂haar).re := integral_re hInv
  rw [he]
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hGeRe

theorem q6 (ρ : Measure ℤ) [IsProbabilityMeasure ρ]
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hRe : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 / 2 → c * t ≤ (1 - cf ρ (t : q0)).re)
    (hNorm : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 / 2 → ‖1 - cf ρ (t : q0)‖ ≤ C * t) :
    Recurrent ρ := by
  intro hsum
  let M := ∑' n, (walkLaw ρ n).real {0}
  have hM : 0 ≤ M := tsum_nonneg (fun _ => measureReal_nonneg)
  let K := c / (2 * (1 + C) ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  let δ := (1 / 2 : ℝ) * Real.exp (-((M + 1) / K))
  have hd₀ : 0 < δ := by dsimp [δ]; positivity
  have hd₁ : δ < 1 / 2 := by
    apply mul_lt_of_lt_one_right (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.exp_lt_one_iff]
    exact neg_neg_of_pos (by positivity)
  let r := 1 - δ
  have hr₀ : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hr : 0 ≤ r := by linarith
  have hrδ : 1 - r = δ := by dsimp [r]; ring
  let f (t : q0) := ((q1 ρ r t)⁻¹).re
  have hdenNorm (t : q0) : 0 < ‖q1 ρ r t‖ :=
    (sub_pos.mpr hr₁).trans_le ((q4 ρ hr t).trans (Complex.re_le_norm _))
  have hf_nonneg (t : q0) : 0 ≤ f t := by
    simp only [f, Complex.inv_re]
    exact div_nonneg ((sub_nonneg.mpr hr₁.le).trans (q4 ρ hr t))
      (Complex.normSq_nonneg _)
  have hf_integrable : Integrable f haar := (q5 ρ hr hr₁).re
  have hupper : (∫ t, f t ∂haar) ≤ M := by
    apply hasSum_le (fun n => ?_) (qt ρ hr hr₁) hsum.hasSum
    exact mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ hr hr₁.le)
  have hlower (t : ℝ) (ht : t ∈ Ioc δ (1 / 2)) : K * t⁻¹ ≤ f (t : q0) := by
    have ht₀ : 0 < t := hd₀.trans ht.1
    have hnum : c * t / 2 ≤ (q1 ρ r (t : q0)).re := by
      rw [qe, hrδ]
      have h' := hRe t ht₀.le ht.2
      nlinarith [mul_le_mul_of_nonneg_left h' hr,
        mul_le_mul_of_nonneg_right hr₀ (show 0 ≤ c * t by positivity)]
    have hden' : ‖q1 ρ r (t : q0)‖ ≤ (1 + C) * t := by
      have he : q1 ρ r (t : q0) =
          ((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - cf ρ (t : q0)) := by
        simp only [q1, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [he]
      calc
        _ ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (1 - cf ρ (t : q0))‖ := norm_add_le _ _
        _ ≤ δ + r * (C * t) := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr,
            Real.norm_of_nonneg (sub_nonneg.mpr hr₁.le), hrδ]
          gcongr
          exact hNorm t ht₀.le ht.2
        _ ≤ (1 + C) * t := by
          nlinarith [ht.1.le, mul_le_of_le_one_left (show 0 ≤ C * t by positivity) hr₁.le]
    have he : K * t⁻¹ = (c * t / 2) / ((1 + C) * t) ^ 2 := by
      dsimp [K]
      field_simp
    rw [he, show f (t : q0) = ((q1 ρ r (t : q0))⁻¹).re by rfl,
      Complex.inv_re, Complex.normSq_eq_norm_sq]
    exact div_le_div₀ ((by positivity : 0 ≤ c * t / 2).trans hnum) hnum
      (sq_pos_of_pos (hdenNorm (t : q0)))
      (pow_le_pow_left₀ (norm_nonneg _) hden' 2)
  have hmp : MeasurePreserving ((↑) : ℝ → q0)
      (volume.restrict (Ioc (0 : ℝ) 1)) haar := by
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using AddCircle.measurePreserving_mk 1 0
  have hIf : IntegrableOn (fun t : ℝ => f (t : q0)) (Ioc 0 1) :=
    hmp.integrable_comp_of_integrable hf_integrable
  have hsub : Ioc δ (1 / 2) ⊆ Ioc (0 : ℝ) 1 :=
    Ioc_subset_Ioc hd₀.le (by norm_num)
  have hIinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume δ (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro t ht
    rw [uIcc_of_le hd₁.le] at ht
    exact (hd₀.trans_le ht.1).ne'
  have hlog : K * Real.log ((1 / 2) / δ) = M + 1 := by
    have he : (1 / 2) / δ = Real.exp ((M + 1) / K) := by
      dsimp [δ]
      rw [Real.exp_neg]
      field_simp
    rw [he, Real.log_exp]
    field_simp
  have hbound : M + 1 ≤ M := calc
    _ = ∫ t in Ioc δ (1 / 2), K * t⁻¹ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hd₁.le,
        integral_inv_of_pos hd₀ (by norm_num), hlog]
    _ ≤ ∫ t in Ioc δ (1 / 2), f (t : q0) := by
      apply setIntegral_mono_on
      · exact hIinv.1.const_mul _
      · exact hIf.mono_set hsub
      · exact measurableSet_Ioc
      · exact hlower
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, f (t : q0) :=
      setIntegral_mono_set hIf (Eventually.of_forall fun _ => hf_nonneg _) (Eventually.of_forall fun _ h => hsub h)
    _ = ∫ t, f t ∂haar := (qc f).symm
    _ ≤ M := hupper
  linarith

end C3Walk

open C3Walk in
theorem OMA.solution : type_of% @OMA.S_mo_232649.main := by
  refine ⟨qm.toMeasure, inferInstance, ?_⟩
  rintro α hα hα₁ ν hν ⟨s, hs⟩
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  obtain ⟨L, hL, hνL⟩ := qh ν s hs
  have := qf qm.toMeasure ν hα.le hα₁
  apply q6 _ (2 * α) (2 * α + (1 - α) * L) (by positivity) (by positivity)
  · intro t ht₀ ht₁
    rw [qr _ _ hα.le hα₁, qp t ht₀ ht₁]
    have hν1 := (Complex.re_le_norm _).trans (qx ν (t : q0))
    simp [Complex.mul_re]
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr hν1)]
  · intro t ht₀ ht₁
    rw [qr _ _ hα.le hα₁, qp t ht₀ ht₁]
    have he : (1 : ℂ) - ((α : ℂ) * ((1 - 2 * t : ℝ) : ℂ) +
        ((1 - α : ℝ) : ℂ) * cf ν (t : q0)) =
        ((2 * α * t : ℝ) : ℂ) + ((1 - α : ℝ) : ℂ) * (1 - cf ν (t : q0)) := by
      push_cast
      ring
    rw [he]
    calc
      _ ≤ ‖((2 * α * t : ℝ) : ℂ)‖ +
          ‖((1 - α : ℝ) : ℂ) * (1 - cf ν (t : q0))‖ := norm_add_le _ _
      _ ≤ 2 * α * t + (1 - α) * (L * t) := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg h1]
        gcongr
        exact hνL t ht₀
      _ = _ := by ring
