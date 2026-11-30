import OMAReductions.R_mo_396509_R1
import Mathlib

/-! Proof of mo-396509.R1.H2.
Shows `exponentialPDFReal 1` is a log-concave probability density with `spread = 1` and
`gain = 1 / 9`, forcing any universal contraction constant `c` to satisfy `c ≤ 1 / 9`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

private lemma expPDF_eq (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  unfold exponentialPDFReal gammaPDFReal
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma integral_eq_Ioi_of_zero_neg {g : ℝ → ℝ} (hg : ∀ x < 0, g x = 0) :
    ∫ x : ℝ, g x = ∫ x in Ioi (0 : ℝ), g x := by
  rw [← integral_Ici_eq_integral_Ioi]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    hg x (lt_of_not_ge hx)).symm

private lemma integrableOn_exp_Ioi {a : ℝ} (ha : 0 < a) (u : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-(a * x))) (Ioi u) := by
  have h := exp_neg_integrableOn_Ioi u ha
  simpa [neg_mul] using h

private lemma integrableOn_mul_exp_Ioi {a : ℝ} (ha : 0 < a) (u : ℝ) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(a * x))) (Ioi u) := by
  have h0 : IntegrableOn (fun x : ℝ => x * Real.exp (-(a * x))) (Ioi 0) := by
    refine ((integrableOn_exp_Ioi (by linarith : 0 < a / 2) 0).const_mul (2 / a)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_of_nonneg (mul_nonneg hx0 (Real.exp_pos _).le)]
    have hexp : (a / 2) * x ≤ Real.exp ((a / 2) * x) := by linarith [Real.add_one_le_exp ((a / 2) * x)]
    have hmul : (a / 2) * x * Real.exp (-(a * x)) ≤ Real.exp ((a / 2) * x) * Real.exp (-(a * x)) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    rw [← Real.exp_add, show (a / 2) * x + -(a * x) = -((a / 2) * x) by ring] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / a)
    have hlhs : (2 / a) * ((a / 2) * x * Real.exp (-(a * x))) = x * Real.exp (-(a * x)) := by
      field_simp [ha.ne']
    linarith
  by_cases hu : 0 ≤ u
  · exact h0.mono_set (Ioi_subset_Ioi hu)
  · push Not at hu
    have hsplit : Ioi u = Ioc u 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi hu.le).symm
    rw [hsplit]
    exact ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).union h0

private lemma hasDerivAt_neg_mul (a x : ℝ) : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := by
  have h := (hasDerivAt_id x).const_mul (-a)
  have hfn : (fun t : ℝ => -a * id t) = (fun t : ℝ => -(a * t)) := by ext t; simp [neg_mul]
  rw [hfn, mul_one] at h
  exact h

private lemma int_exp_Ioi {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ x in Ioi u, Real.exp (-(a * x)) = Real.exp (-(a * u)) / a := by
  have hderiv : ∀ x ∈ Ici u, HasDerivAt (fun t : ℝ => -Real.exp (-(a * t)) / a)
      (Real.exp (-(a * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := hasDerivAt_neg_mul a x
    have h2 : HasDerivAt (fun t : ℝ => -Real.exp (-(a * t)) / a)
        (-(Real.exp (-(a * x)) * (-a)) / a) x := (h1.exp.neg).div_const a
    have hsimp : -(Real.exp (-(a * x)) * (-a)) / a = Real.exp (-(a * x)) := by
      field_simp [ha.ne']
    rwa [hsimp] at h2
  have htend : Tendsto (fun t : ℝ => -Real.exp (-(a * t)) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(a * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop ha tendsto_id)
    simpa using ((Real.tendsto_exp_atBot.comp h1).neg.div_const a)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_Ioi ha u) htend]
  ring

private lemma int_mul_exp_Ioi {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ x in Ioi u, x * Real.exp (-(a * x)) = (a * u + 1) * Real.exp (-(a * u)) / a ^ 2 := by
  have hderiv : ∀ x ∈ Ici u, HasDerivAt (fun t : ℝ => -(a * t + 1) * Real.exp (-(a * t)) / a ^ 2)
      (x * Real.exp (-(a * x))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(a * t + 1)) (-a) x := by
      have h1 : HasDerivAt (fun t : ℝ => a * t + 1) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const (1 : ℝ)
      exact h1.neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (Real.exp (-(a * x)) * (-a)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := hasDerivAt_neg_mul a x
      exact h1.exp
    have hprod := (hlin.mul hexp).div_const (a ^ 2)
    have hsimp : (-a * Real.exp (-(a * x)) + -(a * x + 1) * (Real.exp (-(a * x)) * (-a))) / a ^ 2 =
        x * Real.exp (-(a * x)) := by
      field_simp [ha.ne']
      ring
    rwa [hsimp] at hprod
  have htend : Tendsto (fun t : ℝ => -(a * t + 1) * Real.exp (-(a * t)) / a ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => s * Real.exp (-s)) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h1 : Tendsto (fun t : ℝ => a * t) atTop atTop := Tendsto.const_mul_atTop ha tendsto_id
    have h2 : Tendsto (fun t : ℝ => (a * t) * Real.exp (-(a * t))) atTop (𝓝 0) := h0.comp h1
    have h3 : Tendsto (fun t : ℝ => Real.exp (-(a * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    have h4 : Tendsto (fun t : ℝ => -((a * t) * Real.exp (-(a * t)) + Real.exp (-(a * t))) / a ^ 2)
        atTop (𝓝 0) := by
      simpa using ((h2.add h3).neg.div_const (a ^ 2))
    refine h4.congr fun t => ?_
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_Ioi ha u) htend]
  ring

private lemma int_exp_Ioc {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u) :
    ∫ x in Ioc (0 : ℝ) u, Real.exp (-(a * x)) = (1 - Real.exp (-(a * u))) / a := by
  rw [← intervalIntegral.integral_of_le hu]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ => -Real.exp (-(a * t)) / a)
      (Real.exp (-(a * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := hasDerivAt_neg_mul a x
    have h2 := (h1.exp.neg).div_const a
    have hsimp : -(Real.exp (-(a * x)) * (-a)) / a = Real.exp (-(a * x)) := by
      field_simp [ha.ne']
    rwa [hsimp] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 u)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

private lemma int_mul_exp_Ioc {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u) :
    ∫ x in Ioc (0 : ℝ) u, x * Real.exp (-(a * x)) =
      (1 - (a * u + 1) * Real.exp (-(a * u))) / a ^ 2 := by
  rw [← intervalIntegral.integral_of_le hu]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ => -(a * t + 1) * Real.exp (-(a * t)) / a ^ 2)
      (x * Real.exp (-(a * x))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(a * t + 1)) (-a) x := by
      have h1 : HasDerivAt (fun t : ℝ => a * t + 1) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const (1 : ℝ)
      exact h1.neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (Real.exp (-(a * x)) * (-a)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := hasDerivAt_neg_mul a x
      exact h1.exp
    have hprod := (hlin.mul hexp).div_const (a ^ 2)
    have hsimp : (-a * Real.exp (-(a * x)) + -(a * x + 1) * (Real.exp (-(a * x)) * (-a))) / a ^ 2 =
        x * Real.exp (-(a * x)) := by
      field_simp [ha.ne']
      ring
    rwa [hsimp] at hprod
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 u)]
  simp only [mul_zero, zero_add, neg_zero, Real.exp_zero]
  ring

private lemma inner_abs_exp {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    ∫ z : ℝ, |u - z| * exponentialPDFReal r z =
      u - r⁻¹ + 2 * r⁻¹ * Real.exp (-(r * u)) := by
  rw [integral_eq_Ioi_of_zero_neg (fun z hz => by rw [expPDF_eq, if_neg (not_le.mpr hz), mul_zero])]
  have hcongr : ∫ z in Ioi (0 : ℝ), |u - z| * exponentialPDFReal r z =
      ∫ z in Ioi (0 : ℝ), |u - z| * (r * Real.exp (-(r * z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    rw [expPDF_eq, if_pos (le_of_lt hz)]
  rw [hcongr, ← Ioc_union_Ioi_eq_Ioi hu]
  have hint_left : IntegrableOn (fun z : ℝ => |u - z| * (r * Real.exp (-(r * z)))) (Ioc 0 u) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_right : IntegrableOn (fun z : ℝ => |u - z| * (r * Real.exp (-(r * z)))) (Ioi u) := by
    have h1 : IntegrableOn (fun z : ℝ => (z * Real.exp (-(r * z)) - u * Real.exp (-(r * z))) * r) (Ioi u) :=
      ((integrableOn_mul_exp_Ioi hr u).sub ((integrableOn_exp_Ioi hr u).const_mul u)).mul_const r
    refine h1.congr_fun (fun z hz => ?_) measurableSet_Ioi
    rw [abs_of_neg (sub_neg.mpr hz)]
    ring
  rw [setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hint_left hint_right]
  have hL : ∫ z in Ioc 0 u, |u - z| * (r * Real.exp (-(r * z))) =
      u - r⁻¹ + r⁻¹ * Real.exp (-(r * u)) := by
    have heq : ∫ z in Ioc 0 u, |u - z| * (r * Real.exp (-(r * z))) =
        ∫ z in Ioc 0 u, ((r * u) * Real.exp (-(r * z)) - r * (z * Real.exp (-(r * z)))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
      ring
    rw [heq, integral_sub
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self),
      integral_const_mul, integral_const_mul, int_exp_Ioc hr hu, int_mul_exp_Ioc hr hu]
    field_simp [hr.ne']
    ring
  have hR : ∫ z in Ioi u, |u - z| * (r * Real.exp (-(r * z))) =
      r⁻¹ * Real.exp (-(r * u)) := by
    have heq : ∫ z in Ioi u, |u - z| * (r * Real.exp (-(r * z))) =
        ∫ z in Ioi u, (r * (z * Real.exp (-(r * z))) - (r * u) * Real.exp (-(r * z))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [abs_of_neg (sub_neg.mpr hz)]
      ring
    rw [heq, integral_sub ((integrableOn_mul_exp_Ioi hr u).const_mul r)
      ((integrableOn_exp_Ioi hr u).const_mul (r * u)),
      integral_const_mul, integral_const_mul, int_mul_exp_Ioi hr u, int_exp_Ioi hr u]
    field_simp [hr.ne']
    ring
  rw [hL, hR]
  ring

private lemma spread_exp {r : ℝ} (hr : 0 < r) :
    OMA.S_mo_396509.spread (exponentialPDFReal r) = r⁻¹ := by
  unfold OMA.S_mo_396509.spread
  have hinner : ∀ x : ℝ, 0 ≤ x →
      ∫ y : ℝ, |x - y| * exponentialPDFReal r x * exponentialPDFReal r y =
        exponentialPDFReal r x * (x - r⁻¹ + 2 * r⁻¹ * Real.exp (-(r * x))) := by
    intro x hx
    have hre : (fun y : ℝ => |x - y| * exponentialPDFReal r x * exponentialPDFReal r y) =
        fun y : ℝ => exponentialPDFReal r x * (|x - y| * exponentialPDFReal r y) := by
      ext y; ring
    rw [hre, integral_const_mul, inner_abs_exp hr hx]
  rw [integral_eq_Ioi_of_zero_neg (fun x hx => by
    simp [expPDF_eq, if_neg (not_le.mpr hx)])]
  have hcongr : ∫ x in Ioi (0 : ℝ), (∫ y : ℝ, |x - y| * exponentialPDFReal r x * exponentialPDFReal r y) =
      ∫ x in Ioi (0 : ℝ), (r * (x * Real.exp (-(r * x))) - Real.exp (-(r * x)) +
        2 * Real.exp (-((2 * r) * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [hinner x (le_of_lt hx), expPDF_eq, if_pos (le_of_lt hx)]
    have hexp2 : Real.exp (-(r * x)) * Real.exp (-(r * x)) = Real.exp (-((2 * r) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have : r * Real.exp (-(r * x)) * (x - r⁻¹ + 2 * r⁻¹ * Real.exp (-(r * x))) =
        r * (x * Real.exp (-(r * x))) - (r * r⁻¹) * Real.exp (-(r * x)) +
        2 * (r * r⁻¹) * (Real.exp (-(r * x)) * Real.exp (-(r * x))) := by ring
    rw [this, mul_inv_cancel₀ hr.ne', hexp2]
    ring
  rw [hcongr]
  have h1 : IntegrableOn (fun x : ℝ => r * (x * Real.exp (-(r * x)))) (Ioi 0) :=
    (integrableOn_mul_exp_Ioi hr 0).const_mul r
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(r * x))) (Ioi 0) :=
    integrableOn_exp_Ioi hr 0
  have h3 : IntegrableOn (fun x : ℝ => 2 * Real.exp (-((2 * r) * x))) (Ioi 0) :=
    (integrableOn_exp_Ioi (by linarith) 0).const_mul 2
  have h12 : IntegrableOn (fun x : ℝ => r * (x * Real.exp (-(r * x))) - Real.exp (-(r * x))) (Ioi 0) := h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul,
      int_mul_exp_Ioi hr 0, int_exp_Ioi hr 0, int_exp_Ioi (by linarith : 0 < 2 * r) 0]
  simp only [mul_zero, zero_add, neg_zero, Real.exp_zero]
  field_simp [hr.ne']
  ring

private lemma triple_exp {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ,
      |(x + y) / 2 - z| * exponentialPDFReal r x * exponentialPDFReal r y * exponentialPDFReal r z =
      8 / (9 * r) := by
  have hmid : ∀ x : ℝ, 0 ≤ x →
      ∫ y : ℝ, ∫ z : ℝ,
        |(x + y) / 2 - z| * exponentialPDFReal r x * exponentialPDFReal r y * exponentialPDFReal r z =
      exponentialPDFReal r x * (x / 2 - (2 * r)⁻¹ + 4 / (3 * r) * Real.exp (-((r / 2) * x))) := by
    intro x hx
    rw [integral_eq_Ioi_of_zero_neg (fun y hy => by
      simp [expPDF_eq, if_neg (not_le.mpr hy)])]
    have hcongr_y :
        ∫ y in Ioi (0 : ℝ), (∫ z : ℝ,
          |(x + y) / 2 - z| * exponentialPDFReal r x * exponentialPDFReal r y * exponentialPDFReal r z) =
        exponentialPDFReal r x * ∫ y in Ioi (0 : ℝ),
          ((r / 2) * (y * Real.exp (-(r * y))) + (r * (x / 2 - r⁻¹)) * Real.exp (-(r * y)) +
            (2 * Real.exp (-((r / 2) * x))) * Real.exp (-((3 * r / 2) * y))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hre : (fun z : ℝ => |(x + y) / 2 - z| * exponentialPDFReal r x *
            exponentialPDFReal r y * exponentialPDFReal r z) =
          fun z : ℝ => (exponentialPDFReal r x * exponentialPDFReal r y) *
            (|(x + y) / 2 - z| * exponentialPDFReal r z) := by
        ext z; ring
      rw [hre, integral_const_mul, inner_abs_exp hr (by have : 0 < y := hy; linarith : 0 ≤ (x + y) / 2),
          expPDF_eq r y, if_pos (le_of_lt hy)]
      have hexp_split : Real.exp (-(r * ((x + y) / 2))) =
          Real.exp (-((r / 2) * x)) * Real.exp (-((r / 2) * y)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_y : Real.exp (-(r * y)) * Real.exp (-((r / 2) * y)) =
          Real.exp (-((3 * r / 2) * y)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      have hcalc : exponentialPDFReal r x * (r * Real.exp (-(r * y))) *
          ((x + y) / 2 - r⁻¹ + 2 * r⁻¹ * (Real.exp (-((r / 2) * x)) * Real.exp (-((r / 2) * y)))) =
          exponentialPDFReal r x * ((r / 2) * (y * Real.exp (-(r * y))) +
            (r * (x / 2 - r⁻¹)) * Real.exp (-(r * y)) +
            2 * (r * r⁻¹) * Real.exp (-((r / 2) * x)) *
              (Real.exp (-(r * y)) * Real.exp (-((r / 2) * y)))) := by ring
      rw [hcalc, mul_inv_cancel₀ hr.ne', hexp_y]
      ring
    rw [hcongr_y]
    congr 1
    have h1 : IntegrableOn (fun y : ℝ => (r / 2) * (y * Real.exp (-(r * y)))) (Ioi 0) :=
      (integrableOn_mul_exp_Ioi hr 0).const_mul (r / 2)
    have h2 : IntegrableOn (fun y : ℝ => (r * (x / 2 - r⁻¹)) * Real.exp (-(r * y))) (Ioi 0) :=
      (integrableOn_exp_Ioi hr 0).const_mul _
    have h3 : IntegrableOn (fun y : ℝ => (2 * Real.exp (-((r / 2) * x))) *
        Real.exp (-((3 * r / 2) * y))) (Ioi 0) :=
      (integrableOn_exp_Ioi (by linarith : 0 < 3 * r / 2) 0).const_mul _
    have h12 : IntegrableOn (fun y : ℝ => (r / 2) * (y * Real.exp (-(r * y))) + (r * (x / 2 - r⁻¹)) * Real.exp (-(r * y))) (Ioi 0) := h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        int_mul_exp_Ioi hr 0, int_exp_Ioi hr 0, int_exp_Ioi (by linarith : 0 < 3 * r / 2) 0]
    simp only [mul_zero, zero_add, neg_zero, Real.exp_zero]
    field_simp [hr.ne']
    ring
  rw [integral_eq_Ioi_of_zero_neg (fun x hx => by
    simp [expPDF_eq, if_neg (not_le.mpr hx)])]
  have hcongr_x :
      ∫ x in Ioi (0 : ℝ), (∫ y : ℝ, ∫ z : ℝ,
        |(x + y) / 2 - z| * exponentialPDFReal r x * exponentialPDFReal r y * exponentialPDFReal r z) =
      ∫ x in Ioi (0 : ℝ), ((r / 2) * (x * Real.exp (-(r * x))) - (1 / 2 : ℝ) * Real.exp (-(r * x)) +
        (4 / 3 : ℝ) * Real.exp (-((3 * r / 2) * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [hmid x (le_of_lt hx), expPDF_eq r x, if_pos (le_of_lt hx)]
    have hexp_x : Real.exp (-(r * x)) * Real.exp (-((r / 2) * x)) =
        Real.exp (-((3 * r / 2) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcalc : r * Real.exp (-(r * x)) * (x / 2 - (2 * r)⁻¹ + 4 / (3 * r) * Real.exp (-((r / 2) * x))) =
        (r / 2) * (x * Real.exp (-(r * x))) - (r * (2 * r)⁻¹) * Real.exp (-(r * x)) +
        (r * (4 / (3 * r))) * (Real.exp (-(r * x)) * Real.exp (-((r / 2) * x))) := by ring
    rw [hcalc, hexp_x]
    have hr1 : r * (2 * r)⁻¹ = 1 / 2 := by field_simp [hr.ne']
    have hr2 : r * (4 / (3 * r)) = 4 / 3 := by field_simp [hr.ne']
    rw [hr1, hr2]
  rw [hcongr_x]
  have h1 : IntegrableOn (fun x : ℝ => (r / 2) * (x * Real.exp (-(r * x)))) (Ioi 0) :=
    (integrableOn_mul_exp_Ioi hr 0).const_mul (r / 2)
  have h2 : IntegrableOn (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-(r * x))) (Ioi 0) :=
    (integrableOn_exp_Ioi hr 0).const_mul (1 / 2)
  have h3 : IntegrableOn (fun x : ℝ => (4 / 3 : ℝ) * Real.exp (-((3 * r / 2) * x))) (Ioi 0) :=
    (integrableOn_exp_Ioi (by linarith : 0 < 3 * r / 2) 0).const_mul (4 / 3)
  have h12 : IntegrableOn (fun x : ℝ => (r / 2) * (x * Real.exp (-(r * x))) - (1 / 2 : ℝ) * Real.exp (-(r * x))) (Ioi 0) := h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      int_mul_exp_Ioi hr 0, int_exp_Ioi hr 0, int_exp_Ioi (by linarith : 0 < 3 * r / 2) 0]
  simp only [mul_zero, zero_add, neg_zero, Real.exp_zero]
  field_simp [hr.ne']
  ring

private lemma gain_exp {r : ℝ} (hr : 0 < r) :
    OMA.S_mo_396509.gain (exponentialPDFReal r) = (1 / 9 : ℝ) * OMA.S_mo_396509.spread (exponentialPDFReal r) := by
  unfold OMA.S_mo_396509.gain
  rw [spread_exp hr, triple_exp hr]
  field_simp [hr.ne']
  ring


private lemma isLogConcavePDF_exp1 :
    OMA.S_mo_396509.IsLogConcavePDF (exponentialPDFReal 1) := by
  refine ⟨measurable_exponentialPDFReal 1, exponentialPDFReal_nonneg zero_lt_one, ?_, ?_⟩
  · rw [integral_eq_Ioi_of_zero_neg (fun x hx => by rw [expPDF_eq, if_neg (not_le.mpr hx)])]
    have hcongr : ∫ x in Ioi (0 : ℝ), exponentialPDFReal 1 x =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(1 * x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [expPDF_eq, if_pos (le_of_lt hx), one_mul]
    rw [hcongr, int_exp_Ioi zero_lt_one 0]
    simp
  · intro x y t ht0 ht1
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · have hxy : 0 ≤ (1 - t) * x + t * y := by nlinarith
        rw [expPDF_eq 1 x, expPDF_eq 1 y, expPDF_eq 1 ((1 - t) * x + t * y),
            if_pos hx, if_pos hy, if_pos hxy]
        simp only [one_mul, ← Real.exp_mul, ← Real.exp_add]
        apply le_of_eq
        congr 1
        ring
      · rw [expPDF_eq 1 y, if_neg hy, Real.zero_rpow ht0.ne', mul_zero]
        exact exponentialPDFReal_nonneg zero_lt_one _
    · rw [expPDF_eq 1 x, if_neg hx, Real.zero_rpow (by linarith), zero_mul]
      exact exponentialPDFReal_nonneg zero_lt_one _

theorem OMA.solution : OMA.R_mo_396509_R1.H2 := by
  intro c hc
  have h1 := hc (exponentialPDFReal 1) isLogConcavePDF_exp1
  rw [gain_exp zero_lt_one, spread_exp zero_lt_one] at h1
  norm_num at h1
  exact h1
