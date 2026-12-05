import OMAStatements.S_mo_122983
import Mathlib

/-!
For x in [0,1] the Bernoulli divergence klBern x a is at most the affine function
-x log a - (1-x) log (1-a), because x log x and (1-x) log (1-x) are nonpositive.
Integrating against an admissible law with mean a bounds the mutual information by the
binary entropy h(a) (if the integrand is not integrable the integral is 0, still at most h(a)).
The two-point law a δ_1 + (1-a) δ_0 is admissible and attains h(a).
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_122983.main := by
  intro a ha
  have h1a : 0 ≤ 1 - a := by linarith [ha.2]
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Measure ℝ, μ₀ = ENNReal.ofReal a • Measure.dirac (1 : ℝ)
      + ENNReal.ofReal (1 - a) • Measure.dirac (0 : ℝ) := ⟨_, rfl⟩
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    rw [hμ₀, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha.1 h1a]
    simp⟩
  have hzero : μ₀ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hμ₀, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl, Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ₀ = a * f 1 + (1 - a) * f 0 := by
    intro f
    rw [hμ₀, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal h1a, smul_eq_mul, smul_eq_mul]
  have hmean0 : OMA.S_mo_122983.mean μ₀ = a := by
    rw [OMA.S_mo_122983.mean, hint]
    ring
  have h1 : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → x * Real.log (x / y) ≤ -(x * Real.log y) := by
    intro x y hx hx1 hy
    rcases hx.eq_or_lt with rfl | hx0
    · simp
    rcases hy.eq_or_lt with rfl | hy0
    · simp
    rw [Real.log_div hx0.ne' hy0.ne']
    have := Real.log_nonpos hx hx1
    nlinarith
  refine ⟨⟨μ₀, ⟨hprob, hzero, hmean0⟩, ?_⟩, ?_⟩
  · rw [OMA.S_mo_122983.mutualInfo, hmean0, hint]
    simp [OMA.S_mo_122983.klBern, Real.binEntropy, one_div]
  rintro I ⟨μ, ⟨hp, hsupp, hmean⟩, rfl⟩
  have hm : ∫ x, x ∂μ = a := hmean
  rw [OMA.S_mo_122983.mutualInfo, hmean]
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.2 hsupp
  have hid : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) aestronglyMeasurable_id ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hg : Integrable (fun x : ℝ => (Real.log (1 - a) - Real.log a) * x - Real.log (1 - a)) μ :=
    (hid.const_mul _).sub (integrable_const _)
  have hgi : ∫ x, ((Real.log (1 - a) - Real.log a) * x - Real.log (1 - a)) ∂μ
      = Real.binEntropy a := by
    rw [integral_sub (hid.const_mul _) (integrable_const _), integral_const_mul, hm,
      integral_const, probReal_univ, one_smul, Real.binEntropy, Real.log_inv, Real.log_inv]
    ring
  by_cases hk : Integrable (fun x => OMA.S_mo_122983.klBern x a) μ
  · rw [← hgi]
    refine integral_mono_ae hk hg ?_
    filter_upwards [hae] with x hx
    have e1 := h1 x a hx.1 hx.2 ha.1
    have e2 := h1 (1 - x) (1 - a) (by linarith [hx.2]) (by linarith [hx.1]) h1a
    simp only [OMA.S_mo_122983.klBern]
    linarith
  · rw [integral_undef hk]
    exact Real.binEntropy_nonneg ha.1 ha.2
