import OMAStatements.S_arxiv_2609_10178
import Mathlib

/-!
Since `∫ f = 0`, `∫ R u v f v dv = ∫ w u v f v dv` with the weight `w u v = R u v - c ≥ 0`, whose
integral in either variable is `1 - c`. Expanding `0 ≤ ∫ w u v (f v - t)^2 dv` at a suitable `t`
gives the Cauchy-Schwarz bound `(∫ w u v f v dv)^2 ≤ (1 - c) ∫ w u v f v^2 dv`. Integrating in `u`
and swapping the integrals (Fubini, the weight is bounded) gives `(1 - c)^2 ∫ f^2`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_10178.main := by
  intro X _ μ _ R c B hc hc1 hR hRb hrow hcol f hf hfi hf2 hf0
  have hRu : ∀ u, Measurable (R u) := fun u => hR.comp measurable_prodMk_left
  have hRv : ∀ v, Measurable (fun u => R u v) := fun v => hR.comp measurable_prodMk_right
  have hbu : ∀ u, ∀ᵐ v ∂μ, ‖R u v‖ ≤ B := fun u => ae_of_all _ fun v => by
    obtain ⟨h1, h2⟩ := hRb u v
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hbv : ∀ v, ∀ᵐ u ∂μ, ‖R u v‖ ≤ B := fun v => ae_of_all _ fun u => by
    obtain ⟨h1, h2⟩ := hRb u v
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hW : ∀ u, ∀ᵐ v ∂μ, ‖R u v - c‖ ≤ B - c := fun u => ae_of_all _ fun v => by
    obtain ⟨h1, h2⟩ := hRb u v
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hIu : ∀ u, Integrable (R u) μ := fun u =>
    (integrable_const B).mono' (hRu u).aestronglyMeasurable (hbu u)
  have hIv : ∀ v, Integrable (fun u => R u v) μ := fun v =>
    (integrable_const B).mono' (hRv v).aestronglyMeasurable (hbv v)
  have hw1 : ∀ u, ∫ v, (R u v - c) ∂μ = 1 - c := by
    intro u
    rw [integral_sub (hIu u) (integrable_const c), hrow u]
    simp
  have hw1' : ∀ v, ∫ u, (R u v - c) ∂μ = 1 - c := by
    intro v
    rw [integral_sub (hIv v) (integrable_const c), hcol v]
    simp
  have CS : ∀ u, (∫ v, R u v * f v ∂μ) ^ 2 ≤ (1 - c) * ∫ v, (R u v - c) * f v ^ 2 ∂μ := by
    intro u
    have i1 : Integrable (fun v => (R u v - c) * f v) μ :=
      hfi.bdd_mul ((hRu u).sub_const c).aestronglyMeasurable (hW u)
    have i2 : Integrable (fun v => (R u v - c) * f v ^ 2) μ :=
      hf2.bdd_mul ((hRu u).sub_const c).aestronglyMeasurable (hW u)
    have i0 : Integrable (fun v => R u v - c) μ := (hIu u).sub (integrable_const c)
    have ha : ∫ v, R u v * f v ∂μ = ∫ v, (R u v - c) * f v ∂μ := by
      have e : (fun v => (R u v - c) * f v) = fun v => R u v * f v - c * f v := by
        funext v
        ring
      rw [e, integral_sub (hfi.bdd_mul (hRu u).aestronglyMeasurable (hbu u)) (hfi.const_mul c),
        integral_const_mul, hf0]
      ring
    have hq : ∀ t : ℝ, 0 ≤ (∫ v, (R u v - c) * f v ^ 2 ∂μ) -
        2 * t * (∫ v, (R u v - c) * f v ∂μ) + t ^ 2 * (1 - c) := by
      intro t
      have hnn : 0 ≤ ∫ v, (R u v - c) * (f v - t) ^ 2 ∂μ :=
        integral_nonneg fun v => mul_nonneg (sub_nonneg.2 (hRb u v).1) (sq_nonneg (f v - t))
      have e2 : (fun v => (R u v - c) * (f v - t) ^ 2) = fun v =>
          ((R u v - c) * f v ^ 2 - (2 * t) * ((R u v - c) * f v)) + t ^ 2 * (R u v - c) := by
        funext v
        ring
      have i3 : Integrable
          (fun v => (R u v - c) * f v ^ 2 - (2 * t) * ((R u v - c) * f v)) μ :=
        i2.sub (i1.const_mul (2 * t))
      rw [e2, integral_add i3 (i0.const_mul (t ^ 2)),
        integral_sub i2 (i1.const_mul (2 * t)), integral_const_mul, integral_const_mul,
        hw1 u] at hnn
      linarith
    rw [ha]
    generalize ∫ v, (R u v - c) * f v ∂μ = a at hq ⊢
    generalize ∫ v, (R u v - c) * f v ^ 2 ∂μ = I at hq ⊢
    have hk : 0 < 1 - c := by linarith
    obtain ⟨t, rfl⟩ : ∃ t, a = t * (1 - c) := ⟨a / (1 - c), (div_mul_cancel₀ a hk.ne').symm⟩
    nlinarith [mul_nonneg hk.le (hq t)]
  have hP : Integrable (Function.uncurry fun u v => (R u v - c) * f v ^ 2) (μ.prod μ) := by
    refine ((hf2.comp_snd μ).const_mul (B - c)).mono' ?_ ?_
    · exact ((hR.sub_const c).mul ((hf.comp measurable_snd).pow_const 2)).aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      obtain ⟨h1, h2⟩ := hRb p.1 p.2
      show ‖(R p.1 p.2 - c) * f p.2 ^ 2‖ ≤ (B - c) * f p.2 ^ 2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  calc ∫ u, (∫ v, R u v * f v ∂μ) ^ 2 ∂μ
      ≤ ∫ u, (1 - c) * ∫ v, (R u v - c) * f v ^ 2 ∂μ ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun u => sq_nonneg _)
          (hP.integral_prod_left.const_mul (1 - c)) (ae_of_all _ CS)
    _ = (1 - c) * ∫ v, ∫ u, (R u v - c) * f v ^ 2 ∂μ ∂μ := by
        rw [integral_const_mul, integral_integral_swap hP]
    _ = (1 - c) * ∫ v, (1 - c) * f v ^ 2 ∂μ := by
        refine congrArg (fun x => (1 - c) * x) (integral_congr_ae (ae_of_all _ fun v => ?_))
        show ∫ u, (R u v - c) * f v ^ 2 ∂μ = (1 - c) * f v ^ 2
        rw [integral_mul_const, hw1' v]
    _ = (1 - c) ^ 2 * ∫ v, f v ^ 2 ∂μ := by
        rw [integral_const_mul]
        ring
