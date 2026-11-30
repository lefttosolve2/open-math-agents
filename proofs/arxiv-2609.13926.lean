import OMAStatements.S_arxiv_2609_13926
import Mathlib

namespace L2A
open MeasureTheory OMA.S_arxiv_2609_13926

/-- Gaussian-smoothed mass `H_u(y) = ∫ exp(-‖x-y‖²/(2u)) dμ`. -/
noncomputable def H {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (u : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * u)) ∂μ

/-- `N(y) = E_{ν_y} exp(-c‖x - D_t y‖²)` with `c = 1/(2s) - 1/(2t)`, `ν_y ∝ exp(-‖x-y‖²/2t) μ`. -/
noncomputable def Nf {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (s t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (H μ t y)⁻¹ * ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) *
    Real.exp (-(1 / (2 * s) - 1 / (2 * t)) * ‖x - posteriorMean μ t y‖ ^ 2) ∂μ


theorem integrable_of_cont_K {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hK : ∀ᵐ x ∂μ, x ∈ K)
    {f : EuclideanSpace ℝ (Fin d) → V} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hK.mono fun x hx => hC x hx)

theorem hasFDerivAt_gauss {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hK : ∀ᵐ x ∂μ, x ∈ K)
    {φ : EuclideanSpace ℝ (Fin d) → V} (hφ : Continuous φ) {u : ℝ} (hu : 0 < u)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] V,
      HasFDerivAt (fun y => ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * u)) • φ x ∂μ) L y₀ ∧
      ∀ v, L v = ∫ x, (Real.exp (-‖x - y₀‖ ^ 2 / (2 * u)) / u * inner ℝ (x - y₀) v) • φ x ∂μ := by
  obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨F', hF'⟩ : ∃ F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] V), F' = fun y x => (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u) •
        ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) V (innerSL ℝ (x - y)) (φ x) :=
    ⟨_, rfl⟩
  have hF'c : ∀ y, Continuous (F' y) := by
    intro y
    subst hF'
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u := by
      fun_prop
    refine hc1.smul ?_
    exact ((ContinuousLinearMap.smulRightL ℝ _ V).continuous.comp
      ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const))).clm_apply hφ
  have hF'v : ∀ y x v, F' y x v =
      (Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u * inner ℝ (x - y) v) • φ x := by
    intro y x v
    simp [hF', smul_smul, inner_sub_left, smul_sub]
    rw [← sub_smul, mul_sub]
  have hF'n : ∀ y x, ‖F' y x‖ = Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u * (‖x - y‖ * ‖φ x‖) := by
    intro y x
    rw [hF', norm_smul, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hdiff : ∀ x y, HasFDerivAt (fun y => Real.exp (-‖x - y‖ ^ 2 / (2 * u)) • φ x) (F' y x) y := by
    intro x y
    have hfun : (fun y => Real.exp (-‖x - y‖ ^ 2 / (2 * u)) • φ x) =
        fun y => Real.exp ((-(2 * u)⁻¹) * ‖x - y‖ ^ 2) • φ x := by
      funext y; congr 2; ring
    rw [hfun]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => x - y)
        (-ContinuousLinearMap.id ℝ _) y := (hasFDerivAt_id y).const_sub x
    have h2 := ((h1.norm_sq.const_mul (-(2 * u)⁻¹)).exp).smul_const (φ x)
    refine h2.congr_fderiv ?_
    ext v
    rw [hF'v, ContinuousLinearMap.smulRight_apply,
      show -(2 * u)⁻¹ * ‖x - y‖ ^ 2 = -‖x - y‖ ^ 2 / (2 * u) by ring]
    congr 1
    generalize Real.exp (-‖x - y‖ ^ 2 / (2 * u)) = E
    simp
    field_simp
    rw [inner_sub_left]
    ring
  have hbound : ∀ᵐ x ∂μ, ∀ y ∈ Metric.ball y₀ 1, ‖F' y x‖ ≤ 1 / u * ((R + ‖y₀‖ + 1) * C) := by
    filter_upwards [hK] with x hx y hy
    rw [hF'n]
    have hxR : ‖x‖ ≤ R := by simpa using hR x hx
    have hy1 : ‖y - y₀‖ < 1 := mem_ball_iff_norm.mp hy
    have hy2 := norm_sub_norm_le y y₀
    have hxy : ‖x - y‖ ≤ R + ‖y₀‖ + 1 := by
      have := norm_sub_le x y
      linarith
    have he : Real.exp (-‖x - y‖ ^ 2 / (2 * u)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
    have he' : Real.exp (-‖x - y‖ ^ 2 / (2 * u)) / u ≤ 1 / u := by gcongr
    have hR0 : 0 ≤ R + ‖y₀‖ + 1 := by have := norm_nonneg x; have := norm_nonneg y₀; linarith
    exact mul_le_mul he' (mul_le_mul hxy (hC x hx) (norm_nonneg _) hR0) (by positivity)
      (by positivity)
  refine ⟨∫ x, F' y₀ x ∂μ, ?_, ?_⟩
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => 1 / u * ((R + ‖y₀‖ + 1) * C))
      (Metric.ball_mem_nhds y₀ one_pos)
      (Filter.Eventually.of_forall fun y => (by fun_prop : Continuous
        (fun x => Real.exp (-‖x - y‖ ^ 2 / (2 * u)) • φ x)).aestronglyMeasurable)
      (integrable_of_cont_K hKc hK (by fun_prop)) (hF'c y₀).aestronglyMeasurable hbound
      (integrable_const _) (Filter.Eventually.of_forall fun x y _ => hdiff x y)
  · intro v
    rw [ContinuousLinearMap.integral_apply (integrable_of_cont_K hKc hK (hF'c y₀))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hF'v y₀ x v)

theorem H_pos {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hK : ∀ᵐ x ∂μ, x ∈ K) (u : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < H μ u y :=
  integral_exp_pos (integrable_of_cont_K hKc hK (by fun_prop))

theorem hasFDerivAt_H {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hK : ∀ᵐ x ∂μ, x ∈ K) {u : ℝ}
    (hu : 0 < u) (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt (H μ u) L y₀ ∧
      ∀ v, L v = H μ u y₀ / u * inner ℝ (posteriorMean μ u y₀ - y₀) v := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_gauss hKc hK (φ := fun _ => (1:ℝ)) continuous_const hu y₀
  simp only [smul_eq_mul, mul_one] at hL hLv
  refine ⟨L, hL, ?_⟩
  intro v
  rw [hLv]
  have hh : (∫ x, Real.exp (-‖x - y₀‖ ^ 2 / (2 * u)) ∂μ) ≠ 0 := (H_pos hKc hK u y₀).ne'
  have hint1 : Integrable (fun x => Real.exp (-‖x - y₀‖ ^ 2 / (2 * u)) • x) μ :=
    integrable_of_cont_K hKc hK (by fun_prop)
  have e1 : ∀ x, Real.exp (-‖x - y₀‖ ^ 2 / (2 * u)) / u * inner ℝ (x - y₀) v =
      u⁻¹ * inner ℝ v (Real.exp (-‖x - y₀‖ ^ 2 / (2 * u)) • x) -
        (u⁻¹ * inner ℝ y₀ v) * Real.exp (-‖x - y₀‖ ^ 2 / (2 * u)) := by
    intro x
    rw [inner_sub_left, real_inner_smul_right, real_inner_comm v x]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_sub (integrable_of_cont_K hKc hK (by fun_prop))
      (integrable_of_cont_K hKc hK (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_inner hint1]
  unfold posteriorMean H
  generalize (∫ x, Real.exp (-‖x - y₀‖ ^ 2 / (2 * u)) ∂μ) = I0 at hh ⊢
  generalize (∫ x, Real.exp (-‖x - y₀‖ ^ 2 / (2 * u)) • x ∂μ) = I1
  rw [inner_sub_left, real_inner_smul_left]
  simp only [real_inner_comm v I1, real_inner_comm v y₀]
  field_simp

theorem differentiableAt_pm {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hK : ∀ᵐ x ∂μ, x ∈ K) {u : ℝ}
    (hu : 0 < u) (y₀ : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (posteriorMean μ u) y₀ := by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_gauss hKc hK (φ := id) continuous_id hu y₀
  obtain ⟨L', hL', -⟩ := hasFDerivAt_H hKc hK hu y₀
  have : posteriorMean μ u = fun y =>
      (H μ u y)⁻¹ • ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * u)) • id x ∂μ := by
    funext y; rfl
  rw [this]
  exact (hL'.differentiableAt.inv (H_pos hKc hK u y₀).ne').smul hL.differentiableAt

theorem pointwise_id {d : ℕ} (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    -‖x - ((s / t) • y + (1 - s / t) • z)‖ ^ 2 / (2 * s) =
      (1 - s / t) / (2 * t) * ‖z - y‖ ^ 2 +
        (-‖x - y‖ ^ 2 / (2 * t) + -(1 / (2 * s) - 1 / (2 * t)) * ‖x - z‖ ^ 2) := by
  have h1 : x - ((s / t) • y + (1 - s / t) • z) = (x - z) + (s / t) • (z - y) := by module
  have h2 : x - y = (x - z) + (z - y) := by abel
  rw [h1, h2, norm_add_sq_real, norm_add_sq_real, norm_smul, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

theorem Nf_eq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : IsCompact K) (hK : ∀ᵐ x ∂μ, x ∈ K)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    Nf μ s t y = (H μ t y)⁻¹ * (Real.exp (-((1 - s / t) / (2 * t)) * ‖posteriorMean μ t y - y‖ ^ 2) *
      H μ s ((s / t) • y + (1 - s / t) • posteriorMean μ t y)) := by
  have hHs : H μ s ((s / t) • y + (1 - s / t) • posteriorMean μ t y) =
      Real.exp ((1 - s / t) / (2 * t) * ‖posteriorMean μ t y - y‖ ^ 2) *
        ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) *
          Real.exp (-(1 / (2 * s) - 1 / (2 * t)) * ‖x - posteriorMean μ t y‖ ^ 2) ∂μ := by
    unfold H
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [← Real.exp_add, ← Real.exp_add, pointwise_id s t hs ht]
  rw [hHs, ← mul_assoc (Real.exp (-((1 - s / t) / (2 * t)) * ‖posteriorMean μ t y - y‖ ^ 2)), ← Real.exp_add,
    show -((1 - s / t) / (2 * t)) * ‖posteriorMean μ t y - y‖ ^ 2 +
      (1 - s / t) / (2 * t) * ‖posteriorMean μ t y - y‖ ^ 2 = 0 by ring, Real.exp_zero, one_mul]
  rfl

/-- (B3) calculus step: compatibility forces `N` to be constant along every line through 0. -/
theorem N_const_of_compat {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hK : ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ μ Kᶜ = 0) (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (hcompat : ∀ y, posteriorMean μ s ((s / t) • y + (1 - s / t) • posteriorMean μ t y) = posteriorMean μ t y) :
    ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), Nf μ s t (r • a) = Nf μ s t 0 := by
  obtain ⟨K, hKc, hK0⟩ := hK
  have hK : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; exact hK0
  have ht : 0 < t := hs.trans hst
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ψ = fun y =>
      -Real.log (H μ t y) + -((1 - s / t) / (2 * t)) * ‖posteriorMean μ t y - y‖ ^ 2 +
        Real.log (H μ s ((s / t) • y + (1 - s / t) • posteriorMean μ t y)) := ⟨_, rfl⟩
  have hN : ∀ y, Nf μ s t y = Real.exp (ψ y) := by
    intro y
    rw [Nf_eq hKc hK s t hs ht y, hψdef]
    simp only
    rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (H_pos hKc hK t y),
      Real.exp_log (H_pos hKc hK s _)]
    ring
  have hψ : ∀ y, HasFDerivAt ψ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
    intro y
    obtain ⟨Lt, hLt, hLtv⟩ := hasFDerivAt_H hKc hK ht y
    have hz : HasFDerivAt (posteriorMean μ t) (fderiv ℝ (posteriorMean μ t) y) y :=
      (differentiableAt_pm hKc hK ht y).hasFDerivAt
    set z' := fderiv ℝ (posteriorMean μ t) y
    have hw : HasFDerivAt (fun y => (s / t) • y + (1 - s / t) • posteriorMean μ t y)
        ((s / t) • ContinuousLinearMap.id ℝ _ + (1 - s / t) • z') y :=
      ((hasFDerivAt_id y).const_smul (s / t)).add (hz.const_smul (1 - s / t))
    obtain ⟨Ls, hLs, hLsv⟩ :=
      hasFDerivAt_H hKc hK hs ((s / t) • y + (1 - s / t) • posteriorMean μ t y)
    have h1 := (hLt.log (H_pos hKc hK t y).ne').neg
    have h2 := ((hz.sub (hasFDerivAt_id y)).norm_sq).const_mul (-((1 - s / t) / (2 * t)))
    have h3 := (hLs.comp y hw).log
      (H_pos hKc hK s ((s / t) • y + (1 - s / t) • posteriorMean μ t y)).ne'
    have h4 := (h1.add h2).add h3
    rw [hψdef]
    refine h4.congr_fderiv ?_
    have hq : posteriorMean μ t y - ((s / t) • y + (1 - s / t) • posteriorMean μ t y) =
        (s / t) • (posteriorMean μ t y - y) := by module
    have hHt := (H_pos hKc hK t y).ne'
    have hHs := (H_pos hKc hK s ((s / t) • y + (1 - s / t) • posteriorMean μ t y)).ne'
    have hLsv' : ∀ v, Ls v = H μ s ((s / t) • y + (1 - s / t) • posteriorMean μ t y) / t *
        inner ℝ (posteriorMean μ t y - y) v := by
      intro v
      rw [hLsv, hcompat, hq, real_inner_smul_left]
      field_simp
      try ring
    ext v
    simp only [Function.comp_apply]
    generalize H μ s ((s / t) • y + (1 - s / t) • posteriorMean μ t y) = Hs at hHs hLsv' ⊢
    generalize H μ t y = Ht at hHt hLtv ⊢
    simp [hLtv, hLsv', inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right]
    field_simp
    ring
  have hconst := is_const_of_fderiv_eq_zero (fun y => (hψ y).differentiableAt)
    (fun y => (hψ y).fderiv)
  intro a r
  rw [hN, hN, hconst (r • a) 0]

end L2A


namespace L2B
open MeasureTheory OMA.S_arxiv_2609_13926

/-- Gaussian-smoothed mass `H_u(y) = ∫ exp(-‖x-y‖²/(2u)) dμ`. -/
noncomputable def H {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (u : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * u)) ∂μ

/-- `N(y) = E_{ν_y} exp(-c‖x - D_t y‖²)` with `c = 1/(2s) - 1/(2t)`, `ν_y ∝ exp(-‖x-y‖²/2t) μ`. -/
noncomputable def Nf {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (s t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (H μ t y)⁻¹ * ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * t)) *
    Real.exp (-(1 / (2 * s) - 1 / (2 * t)) * ‖x - posteriorMean μ t y‖ ^ 2) ∂μ

/-- Gaussian kernel. -/
noncomputable def gk {d : ℕ} (t : ℝ) (y x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * t))

lemma gk_pos {d : ℕ} (t : ℝ) (y x : EuclideanSpace ℝ (Fin d)) : 0 < gk t y x := Real.exp_pos _

lemma gk_le_one {d : ℕ} {t : ℝ} (ht : 0 < t) (y x : EuclideanSpace ℝ (Fin d)) : gk t y x ≤ 1 := by
  unfold gk
  rw [← Real.exp_zero, Real.exp_le_exp, neg_div, neg_nonpos]
  positivity

lemma gk_cont {d : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : Continuous (gk t y) := by
  unfold gk; fun_prop

lemma gk_int {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) : Integrable (gk t y) μ :=
  Integrable.of_bound (gk_cont t y).aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (gk_pos t y x).le]; exact gk_le_one ht y x)

lemma gka_int {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 < t) (y a : EuclideanSpace ℝ (Fin d)) {M : ℝ}
    (hA : ∀ᵐ x ∂μ, ‖x - a‖ ≤ 2 * M) : Integrable (fun x => gk t y x * ‖x - a‖) μ :=
  Integrable.of_bound ((gk_cont t y).mul (continuous_id.sub continuous_const).norm).aestronglyMeasurable
    (2 * M) (by
      filter_upwards [hA] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (gk_pos t y x).le (norm_nonneg _))]
      have := gk_le_one ht y x
      nlinarith [norm_nonneg (x - a), gk_pos t y x])

lemma H_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    H μ t y = ∫ x, gk t y x ∂μ := rfl

lemma pm_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    posteriorMean μ t y = (H μ t y)⁻¹ • ∫ x, gk t y x • x ∂μ := rfl

lemma Nf_eq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (s t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Nf μ s t y = (H μ t y)⁻¹ * ∫ x, gk t y x *
      Real.exp (-(1 / (2 * s) - 1 / (2 * t)) * ‖x - posteriorMean μ t y‖ ^ 2) ∂μ := rfl

lemma H_pos {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) : 0 < H μ t y := by
  rw [H_eq]; unfold gk
  exact integral_exp_pos (gk_int μ ht y)

lemma c_pos {s t : ℝ} (hs : 0 < s) (hst : s < t) : 0 < 1 / (2 * s) - 1 / (2 * t) := by
  have : 1 / (2 * t) < 1 / (2 * s) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

lemma eq_dirac_of_compl {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (z : EuclideanSpace ℝ (Fin d)) (h : μ {z}ᶜ = 0) : μ = Measure.dirac z := by
  have h1 : μ {z} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton z)).mp h
  calc μ = μ.restrict {z} := (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr h)).symm
    _ = Measure.dirac z := by rw [Measure.restrict_singleton, h1, one_smul]

lemma gke_int {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 < t) (y z : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x => gk t y x * Real.exp (-c * ‖x - z‖ ^ 2)) μ :=
  Integrable.of_bound ((gk_cont t y).mul (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (gk_pos t y x).le (Real.exp_pos _).le)]
      have h1 : Real.exp (-c * ‖x - z‖ ^ 2) ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp]; nlinarith [sq_nonneg ‖x - z‖]
      exact mul_le_one₀ (gk_le_one ht y x) (Real.exp_pos _).le h1)

lemma int_lt_H {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : 0 < t) (y z : EuclideanSpace ℝ (Fin d)) (hz : μ ≠ Measure.dirac z) {c : ℝ} (hc : 0 < c) :
    ∫ x, gk t y x * Real.exp (-c * ‖x - z‖ ^ 2) ∂μ < H μ t y := by
  have hgi := gk_int μ ht y
  have hfi := gke_int μ ht y z hc.le
  have hpos : 0 < ∫ x, (gk t y x - gk t y x * Real.exp (-c * ‖x - z‖ ^ 2)) ∂μ := by
    have hnn : 0 ≤ fun x => gk t y x - gk t y x * Real.exp (-c * ‖x - z‖ ^ 2) := fun x => by
      have h1 : Real.exp (-c * ‖x - z‖ ^ 2) ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp]; nlinarith [sq_nonneg ‖x - z‖]
      have := gk_pos t y x
      show 0 ≤ gk t y x - gk t y x * Real.exp (-c * ‖x - z‖ ^ 2)
      nlinarith
    rw [integral_pos_iff_support_of_nonneg hnn (hgi.sub hfi)]
    have hsub : ({z}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ⊆
        Function.support fun x => gk t y x - gk t y x * Real.exp (-c * ‖x - z‖ ^ 2) := by
      intro x hx
      have hx' : x ≠ z := by simpa using hx
      have hxz : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx')
      have h1 : Real.exp (-c * ‖x - z‖ ^ 2) < 1 := by
        rw [← Real.exp_zero, Real.exp_lt_exp]; nlinarith [mul_pos hc (pow_pos hxz 2)]
      have := gk_pos t y x
      rw [Function.mem_support]
      exact (by nlinarith : (0 : ℝ) < gk t y x - gk t y x * Real.exp (-c * ‖x - z‖ ^ 2)).ne'
    have hne : μ {z}ᶜ ≠ 0 := fun h => hz (eq_dirac_of_compl μ z h)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (measure_mono hsub)
  rw [integral_sub hgi hfi] at hpos
  rw [H_eq]; linarith

lemma Nf_ge {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (a y : EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ᵐ x ∂μ, ‖x - a‖ ≤ 2 * M) {c : ℝ} (hc : 0 ≤ c) {η : ℝ}
    (hm : ∫ x, gk t y x * ‖x - a‖ ∂μ ≤ η * H μ t y) :
    1 - 8 * c * M * η ≤ (H μ t y)⁻¹ * ∫ x, gk t y x *
      Real.exp (-c * ‖x - posteriorMean μ t y‖ ^ 2) ∂μ := by
  have hH := H_pos μ ht y
  have hgi := gk_int μ ht y
  have hga := gka_int μ ht y a hA
  have hgx : Integrable (fun x => gk t y x • x) μ :=
    Integrable.of_bound ((gk_cont t y).smul continuous_id).aestronglyMeasurable (2 * M + ‖a‖) (by
      filter_upwards [hA] with x hx
      rw [norm_smul, Real.norm_of_nonneg (gk_pos t y x).le]
      have := gk_le_one ht y x
      have := gk_pos t y x
      have h3 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa using norm_add_le (x - a) a
      nlinarith [norm_nonneg x])
  have hga' : Integrable (fun x => gk t y x • a) μ := hgi.smul_const a
  obtain ⟨m, hmdef⟩ : ∃ m, m = (H μ t y)⁻¹ * ∫ x, gk t y x * ‖x - a‖ ∂μ := ⟨_, rfl⟩
  have hIeq : ∫ x, gk t y x * ‖x - a‖ ∂μ = H μ t y * m := by
    rw [hmdef, mul_inv_cancel_left₀ hH.ne']
  have hm_le : m ≤ η := by rw [hmdef, inv_mul_le_iff₀ hH]; linarith
  have hI_le : ∫ x, gk t y x * ‖x - a‖ ∂μ ≤ 2 * M * H μ t y := by
    rw [H_eq, ← integral_const_mul]
    refine integral_mono_ae hga (hgi.const_mul _) ?_
    filter_upwards [hA] with x hx
    have := gk_pos t y x
    nlinarith
  have hm_le2 : m ≤ 2 * M := by rw [hmdef, inv_mul_le_iff₀ hH]; linarith
  have hm0 : 0 ≤ m := by
    rw [hmdef]
    exact mul_nonneg (inv_nonneg.mpr hH.le)
      (integral_nonneg fun x => mul_nonneg (gk_pos t y x).le (norm_nonneg _))
  have hint : ∫ x, gk t y x • (x - a) ∂μ = (∫ x, gk t y x • x ∂μ) - H μ t y • a := by
    simp_rw [smul_sub]
    rw [integral_sub hgx hga', integral_smul_const, H_eq]
  have hz : ‖posteriorMean μ t y - a‖ ≤ m := by
    have : posteriorMean μ t y - a = (H μ t y)⁻¹ • ∫ x, gk t y x • (x - a) ∂μ := by
      rw [hint, smul_sub, inv_smul_smul₀ hH.ne', pm_eq]
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le), hmdef]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hH.le)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext x; rw [norm_smul, Real.norm_of_nonneg (gk_pos t y x).le]
  generalize posteriorMean μ t y = z at hz ⊢
  have hfi := gke_int μ ht y z hc
  have hpt : ∀ᵐ x ∂μ, gk t y x - gk t y x * Real.exp (-c * ‖x - z‖ ^ 2) ≤
      (4 * c * M) * (gk t y x * ‖x - a‖) + (4 * c * M * m) * gk t y x := by
    filter_upwards [hA] with x hx
    have hg := gk_pos t y x
    have h1 : 1 - c * ‖x - z‖ ^ 2 ≤ Real.exp (-c * ‖x - z‖ ^ 2) := by
      linarith [Real.add_one_le_exp (-c * ‖x - z‖ ^ 2)]
    have h2 : ‖x - z‖ ≤ ‖x - a‖ + m := by
      have := norm_sub_le_norm_sub_add_norm_sub x a z
      rw [norm_sub_rev a z] at this; linarith
    have h3 : ‖x - z‖ ^ 2 ≤ 4 * M * (‖x - a‖ + m) := by
      have h0 := norm_nonneg (x - z)
      nlinarith [norm_nonneg (x - a)]
    have h4 : c * ‖x - z‖ ^ 2 ≤ c * (4 * M * (‖x - a‖ + m)) := mul_le_mul_of_nonneg_left h3 hc
    have h5 : gk t y x * (1 - Real.exp (-c * ‖x - z‖ ^ 2)) ≤
        gk t y x * (c * (4 * M * (‖x - a‖ + m))) := mul_le_mul_of_nonneg_left (by linarith) hg.le
    calc gk t y x - gk t y x * Real.exp (-c * ‖x - z‖ ^ 2)
        = gk t y x * (1 - Real.exp (-c * ‖x - z‖ ^ 2)) := by ring
      _ ≤ gk t y x * (c * (4 * M * (‖x - a‖ + m))) := h5
      _ = _ := by ring
  have hmono : ∫ x, (gk t y x - gk t y x * Real.exp (-c * ‖x - z‖ ^ 2)) ∂μ ≤
      ∫ x, ((4 * c * M) * (gk t y x * ‖x - a‖) + (4 * c * M * m) * gk t y x) ∂μ :=
    integral_mono_ae (hgi.sub hfi)
    ((hga.const_mul (4 * c * M)).add (hgi.const_mul (4 * c * M * m))) hpt
  rw [integral_sub hgi hfi, integral_add (hga.const_mul _) (hgi.const_mul _), integral_const_mul,
    integral_const_mul, hIeq, ← H_eq] at hmono
  rw [le_inv_mul_iff₀ hH]
  have : c * M * H μ t y * m ≤ c * M * H μ t y * η :=
    mul_le_mul_of_nonneg_left hm_le (by positivity)
  nlinarith

lemma conc {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (a : EuclideanSpace ℝ (Fin d)) {M : ℝ} (hMdef : M = ‖a‖) (hA : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hB : ∀ ρ : ℝ, 0 < ρ → 0 < μ (Metric.ball a ρ)) {t : ℝ} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Λ : ℝ, ∀ r : ℝ, Λ ≤ r → ∫ x, gk t (r • a) x * ‖x - a‖ ∂μ ≤ (2 * δ) * H μ t (r • a) := by
  have hM : 0 ≤ M := by rw [hMdef]; exact norm_nonneg a
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min (δ / 2) (δ ^ 2 / (8 * M + 8)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact lt_min (by positivity) (by positivity)
  have hρ1 : ρ ≤ δ / 2 := by rw [hρdef]; exact min_le_left _ _
  have hρ2 : ρ * (8 * M + 8) ≤ δ ^ 2 := by
    have : ρ ≤ δ ^ 2 / (8 * M + 8) := by rw [hρdef]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hρδ : ρ ^ 2 + 2 * M * ρ ≤ δ ^ 2 / 2 := by
    nlinarith [mul_le_mul hρ1 hρ1 hρ.le (by positivity)]
  obtain ⟨p, hpdef⟩ : ∃ p, p = μ.real (Metric.ball a ρ) := ⟨_, rfl⟩
  have hp : 0 < p := by
    rw [hpdef]; exact ENNReal.toReal_pos (hB ρ hρ).ne' (measure_ne_top _ _)
  refine ⟨max 1 (8 * t * M / (δ ^ 3 * p)), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_of_max_le_left hr
  have hr2 : 8 * t * M ≤ r * (δ ^ 3 * p) := by
    have := le_of_max_le_right hr
    rwa [div_le_iff₀ (by positivity)] at this
  have hid : ∀ x : EuclideanSpace ℝ (Fin d), gk t (r • a) x = Real.exp
      ((-(r - 1) ^ 2 * M ^ 2 - r * ‖x - a‖ ^ 2 + (r - 1) * (‖x‖ ^ 2 - M ^ 2)) / (2 * t)) := by
    intro x
    unfold gk
    congr 1
    rw [norm_sub_sq_real x (r • a), norm_sub_sq_real x a, inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r), hMdef]
    ring
  have hU : ∀ᵐ x ∂μ, gk t (r • a) x ≤
      Real.exp ((-(r - 1) ^ 2 * M ^ 2 - r * ‖x - a‖ ^ 2) / (2 * t)) := by
    filter_upwards [hA] with x hx
    rw [hid, Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity)]
    have : (r - 1) * (‖x‖ ^ 2 - M ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith [norm_nonneg x])
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L, L = (-(r - 1) ^ 2 * M ^ 2 - r * (ρ ^ 2 + 2 * M * ρ)) / (2 * t) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (-(r - 1) ^ 2 * M ^ 2 - r * δ ^ 2) / (2 * t) := ⟨_, rfl⟩
  have hL : ∀ᵐ x ∂μ, x ∈ Metric.ball a ρ → Real.exp L ≤ gk t (r • a) x := by
    filter_upwards [hA] with x hx hxb
    rw [Metric.mem_ball, dist_eq_norm] at hxb
    rw [hid, hLdef, Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity)]
    have h1 : M - ‖x‖ ≤ ρ := by
      have := norm_sub_norm_le a x
      rw [norm_sub_rev] at this; linarith [hMdef]
    have h2 : M ^ 2 - ‖x‖ ^ 2 ≤ 2 * M * ρ := by
      nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_left hx hρ.le,
        mul_le_mul_of_nonneg_right h1 (by linarith [norm_nonneg x] : (0 : ℝ) ≤ M + ‖x‖)]
    have h3 : ‖x - a‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg (x - a)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ r),
      mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ r - 1), mul_nonneg hM hρ.le]
  have hgi := gk_int μ ht (r • a)
  have hHlow : p * Real.exp L ≤ H μ t (r • a) := by
    rw [H_eq, hpdef, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_ball]
    refine integral_mono_ae ((integrable_const _).indicator measurableSet_ball) hgi ?_
    filter_upwards [hL] with x hx
    by_cases hxb : x ∈ Metric.ball a ρ
    · rw [Set.indicator_of_mem hxb]; exact hx hxb
    · rw [Set.indicator_of_notMem hxb]; exact (gk_pos _ _ _).le
  have hA2 : ∀ᵐ x ∂μ, ‖x - a‖ ≤ 2 * M := by
    filter_upwards [hA] with x hx
    linarith [norm_sub_le x a, hMdef]
  have hnum : ∫ x, gk t (r • a) x * ‖x - a‖ ∂μ ≤ δ * H μ t (r • a) + 2 * M * Real.exp Q := by
    have hint1 := gka_int μ ht (r • a) a hA2
    rw [H_eq, ← integral_const_mul]
    have : (∫ x, δ * gk t (r • a) x ∂μ) + 2 * M * Real.exp Q =
        ∫ x, (δ * gk t (r • a) x + 2 * M * Real.exp Q) ∂μ := by
      rw [integral_add (hgi.const_mul _) (integrable_const _)]; simp
    rw [this]
    refine integral_mono_ae hint1 ((hgi.const_mul _).add (integrable_const _)) ?_
    filter_upwards [hA2, hU] with x hxa hux
    have hg := gk_pos t (r • a) x
    have hq := Real.exp_pos Q
    by_cases hδx : ‖x - a‖ ≤ δ
    · have := mul_le_mul_of_nonneg_left hδx hg.le
      nlinarith [mul_nonneg hM hq.le]
    · replace hδx := not_le.mp hδx
      have h1 : gk t (r • a) x ≤ Real.exp Q := by
        refine hux.trans (Real.exp_le_exp.mpr ?_)
        rw [hQdef, div_le_div_iff_of_pos_right (by positivity)]
        have := mul_le_mul hδx.le hδx.le hδ.le (norm_nonneg _)
        nlinarith
      have h2 : gk t (r • a) x * ‖x - a‖ ≤ Real.exp Q * (2 * M) :=
        mul_le_mul h1 hxa (norm_nonneg _) hq.le
      nlinarith [mul_nonneg hδ.le hg.le]
  have hkey : 2 * M * Real.exp Q ≤ δ * (p * Real.exp L) := by
    have hu : 2 * M ≤ δ * p * Real.exp (r * δ ^ 2 / (4 * t)) := by
      have h1 := Real.add_one_le_exp (r * δ ^ 2 / (4 * t))
      have h2 : 2 * M ≤ δ * p * (r * δ ^ 2 / (4 * t)) := by
        rw [show δ * p * (r * δ ^ 2 / (4 * t)) = r * (δ ^ 3 * p) / (4 * t) by ring,
          le_div_iff₀ (by positivity)]
        linarith
      have h3 : 0 ≤ r * δ ^ 2 / (4 * t) := by positivity
      nlinarith [mul_pos hδ hp]
    have hQL : Real.exp Q * Real.exp (r * δ ^ 2 / (4 * t)) ≤ Real.exp L := by
      rw [← Real.exp_add, Real.exp_le_exp, hQdef, hLdef]
      have e1 : (-(r - 1) ^ 2 * M ^ 2 - r * δ ^ 2) / (2 * t) + r * δ ^ 2 / (4 * t) -
          (-(r - 1) ^ 2 * M ^ 2 - r * (ρ ^ 2 + 2 * M * ρ)) / (2 * t) =
          r * (ρ ^ 2 + 2 * M * ρ - δ ^ 2 / 2) / (2 * t) := by ring
      have e2 : r * (ρ ^ 2 + 2 * M * ρ - δ ^ 2 / 2) / (2 * t) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by positivity)
      linarith
    calc 2 * M * Real.exp Q ≤ δ * p * Real.exp (r * δ ^ 2 / (4 * t)) * Real.exp Q :=
          mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = δ * p * (Real.exp Q * Real.exp (r * δ ^ 2 / (4 * t))) := by ring
      _ ≤ δ * p * Real.exp L := mul_le_mul_of_nonneg_left hQL (by positivity)
      _ = δ * (p * Real.exp L) := by ring
  have hfin := mul_le_mul_of_nonneg_left hHlow hδ.le
  linarith

/-- (B2) `N < 1` when `μ` is not a point mass. -/
theorem Nf_lt_one {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hK : ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ μ Kᶜ = 0)
    (hpt : ∀ a, μ ≠ Measure.dirac a) (s t : ℝ) (hs : 0 < s) (hst : s < t) (y : EuclideanSpace ℝ (Fin d)) :
    Nf μ s t y < 1 := by
  have ht : 0 < t := hs.trans hst
  rw [Nf_eq, inv_mul_lt_iff₀ (H_pos μ ht y), mul_one]
  exact int_lt_H μ ht y _ (hpt _) (c_pos hs hst)

/-- (B1) along a ray towards a farthest point of the support, `N → 1`. -/
theorem Nf_ray_tendsto {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hK : ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ μ Kᶜ = 0) (s t : ℝ) (hs : 0 < s) (hst : s < t) :
    ∃ a : EuclideanSpace ℝ (Fin d), ∀ ε : ℝ, 0 < ε → ∃ Λ : ℝ, ∀ r : ℝ, Λ ≤ r → 1 - ε ≤ Nf μ s t (r • a) := by
  obtain ⟨K, hKc, hK0⟩ := hK
  have ht : 0 < t := hs.trans hst
  have hS : ∀ᵐ x ∂μ, x ∈ K ∩ μ.support := Filter.inter_mem (mem_ae_iff.mpr hK0) Measure.support_mem_ae
  have hSc : IsCompact (K ∩ μ.support) := hKc.inter_right Measure.isClosed_support
  obtain ⟨a, haS, hamax⟩ := hSc.exists_isMaxOn hS.exists continuous_norm.continuousOn
  have hA : ∀ᵐ x ∂μ, ‖x‖ ≤ ‖a‖ := hS.mono fun x hx => isMaxOn_iff.mp hamax x hx
  have hB : ∀ ρ : ℝ, 0 < ρ → 0 < μ (Metric.ball a ρ) := fun ρ hρ =>
    (Measure.mem_support_iff_forall a).mp haS.2 _ (Metric.ball_mem_nhds a hρ)
  refine ⟨a, fun ε hε => ?_⟩
  have hc := c_pos hs hst
  have hd : 0 < 16 * (1 / (2 * s) - 1 / (2 * t)) * ‖a‖ + 1 := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = ε / (16 * (1 / (2 * s) - 1 / (2 * t)) * ‖a‖ + 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδε : δ * (16 * (1 / (2 * s) - 1 / (2 * t)) * ‖a‖ + 1) = ε := by
    rw [hδdef, div_mul_cancel₀ _ hd.ne']
  obtain ⟨Λ, hΛ⟩ := conc μ a rfl hA hB ht hδ
  refine ⟨Λ, fun r hr => ?_⟩
  have hA2 : ∀ᵐ x ∂μ, ‖x - a‖ ≤ 2 * ‖a‖ := by
    filter_upwards [hA] with x hx
    linarith [norm_sub_le x a]
  have h := Nf_ge μ ht a (r • a) (norm_nonneg a) hA2 hc.le (hΛ r hr)
  rw [Nf_eq]
  refine le_trans ?_ h
  have : 0 ≤ (1 / (2 * s) - 1 / (2 * t)) * ‖a‖ := by positivity
  nlinarith

end L2B


namespace L2C
open MeasureTheory OMA.S_arxiv_2609_13926

lemma key_id {d : ℕ} (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y z : EuclideanSpace ℝ (Fin d)) :
    ‖x - ((s / t) • y + (1 - s / t) • z)‖ ^ 2 / (2 * s) - ‖z - ((s / t) • y + (1 - s / t) • z)‖ ^ 2 / (2 * s)
      = ‖x - y‖ ^ 2 / (2 * t) - ‖z - y‖ ^ 2 / (2 * t) + (1 / (2 * s) - 1 / (2 * t)) * ‖x - z‖ ^ 2 := by
  have h1 : x - ((s / t) • y + (1 - s / t) • z) = (x - z) + (s / t) • (z - y) := by
    module
  have h2 : z - ((s / t) • y + (1 - s / t) • z) = (s / t) • (z - y) := by module
  have h3 : x - y = (x - z) + (z - y) := by abel
  rw [h1, h2, h3, norm_add_sq_real, norm_add_sq_real, norm_smul, inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

theorem compat {d : ℕ} (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (R : EuclideanSpace ℝ (Fin d) → EReal) (hbot : ∀ x, R x ≠ ⊥) (x0 : EuclideanSpace ℝ (Fin d)) (hx0 : R x0 ≠ ⊤)
    (y z p : EuclideanSpace ℝ (Fin d)) (hz : IsProx R t y z)
    (hp : IsProx R s ((s / t) • y + (1 - s / t) • z) p) : p = z := by
  have ht : 0 < t := hs.trans hst
  set w := (s / t) • y + (1 - s / t) • z with hw
  have hfin : ∀ q : EuclideanSpace ℝ (Fin d), R q ≠ ⊤ → ∃ r : ℝ, R q = (r : EReal) := fun q hq =>
    ⟨(R q).toReal, (EReal.coe_toReal hq (hbot q)).symm⟩
  obtain ⟨r0, hr0⟩ := hfin x0 hx0
  have hzfin : R z ≠ ⊤ := by
    intro h
    have := hz x0
    rw [h, hr0] at this
    rw [EReal.top_add_of_ne_bot (by simp), ← EReal.coe_add] at this
    exact absurd this (not_le.mpr (EReal.coe_lt_top _))
  have hpfin : R p ≠ ⊤ := by
    intro h
    have := hp x0
    rw [h, hr0] at this
    exact absurd this (by
      rw [EReal.top_add_of_ne_bot (by simp)]; exact not_le.mpr (EReal.coe_lt_top _))
  obtain ⟨rz, hrz⟩ := hfin z hzfin
  obtain ⟨rp, hrp⟩ := hfin p hpfin
  have h1 := hz p
  have h2 := hp z
  rw [hrz, hrp, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [hrz, hrp, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  have hk := key_id s t hs ht p y z
  have hc : 0 < 1 / (2 * s) - 1 / (2 * t) := by
    have : 1 / (2 * t) < 1 / (2 * s) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have hn : (1 / (2 * s) - 1 / (2 * t)) * ‖p - z‖ ^ 2 ≤ 0 := by
    rw [← hw] at hk
    linarith
  have : ‖p - z‖ ^ 2 ≤ 0 := by
    by_contra hne
    push Not at hne
    have := mul_pos hc hne
    linarith
  have h0 : ‖p - z‖ = 0 := by nlinarith [norm_nonneg (p - z)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end L2C

open OMA.S_arxiv_2609_13926 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13926.main := by
  intro d μ _ hK hpt s t hs hst
  rintro ⟨R, hbot, ⟨x0, hx0⟩, _, hRs, hRt⟩
  have hcompat : ∀ y, posteriorMean μ s ((s / t) • y + (1 - s / t) • posteriorMean μ t y)
      = posteriorMean μ t y := fun y =>
    L2C.compat s t hs hst R hbot x0 hx0 y _ _ (hRt y) (hRs _)
  have hconst := L2A.N_const_of_compat μ hK s t hs hst hcompat
  obtain ⟨a, ha⟩ := L2B.Nf_ray_tendsto μ hK s t hs hst
  have hlt := L2B.Nf_lt_one μ hK hpt s t hs hst 0
  obtain ⟨Λ, hΛ⟩ := ha ((1 - L2B.Nf μ s t 0) / 2) (by linarith)
  have h1 := hΛ (max Λ 0) (le_max_left _ _)
  have h2 : L2B.Nf μ s t ((max Λ 0) • a) = L2B.Nf μ s t 0 := hconst a (max Λ 0)
  linarith
