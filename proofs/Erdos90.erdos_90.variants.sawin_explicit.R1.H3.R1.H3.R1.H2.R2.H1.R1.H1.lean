import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1

-- Step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1
-- Credit: @edwardlee23

/-!
Moments of the product-of-Gaussians kernel. The base density 2πx·exp(-πx²) has moment of order t
equal to π^(-t/2) Γ(1+t/2) by the Gamma integral. For the multiplicative convolution, Fubini on
(0, ∞)² and the substitution x = y·u turn the moment of order t into the product of the moments.
-/

namespace OMA.HeckeKernelMoments
open Real MeasureTheory Set

noncomputable def g (x : ℝ) : ℝ := 2 * π * x * exp (-(π * x ^ 2))

noncomputable def kern (k : ℕ) : ℝ → ℝ := (@Nat.rec (fun _ => ℝ → ℝ) (fun x : ℝ => 2 * π * x * exp (-(π * x ^ 2))) (fun _ φ x => ∫ y in Ioi (0:ℝ), φ (x / y) * (2 * π * y * exp (-(π * y ^ 2))) / y)) k

lemma g_meas : Measurable g := by unfold g; fun_prop

lemma scaled {φ : ℝ → ℝ} {t c M : ℝ} (hc : 0 < c)
    (hi : IntegrableOn (fun x => φ x * x ^ t) (Ioi 0))
    (hv : ∫ x in Ioi (0:ℝ), φ x * x ^ t = M) :
    IntegrableOn (fun x => φ (c * x) * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), φ (c * x) * x ^ t = (c ^ (t+1))⁻¹ * M := by
  set g : ℝ → ℝ := fun u => (c ^ t)⁻¹ * (φ u * u ^ t) with hg
  have hct : (0:ℝ) < c ^ t := Real.rpow_pos_of_pos hc t
  have key : ∀ x ∈ Ioi (0:ℝ), φ (c * x) * x ^ t = g (c * x) := by
    intro x hx
    have hx' : (0:ℝ) ≤ x := le_of_lt hx
    simp only [hg]
    rw [Real.mul_rpow hc.le hx']
    field_simp
  have gi : IntegrableOn g (Ioi 0) := hi.const_mul _
  constructor
  · have := (integrableOn_Ioi_comp_mul_left_iff g 0 hc).mpr (by rwa [mul_zero])
    exact this.congr_fun (fun x hx => (key x hx).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi key, integral_comp_mul_left_Ioi g 0 hc, mul_zero]
    simp only [hg, smul_eq_mul]
    rw [integral_const_mul, hv, Real.rpow_add_one hc.ne']
    field_simp


lemma kern_meas (k : ℕ) : Measurable (kern k) := by
  induction k with
  | zero => exact g_meas
  | succ k ih =>
    have hF : StronglyMeasurable (fun p : ℝ × ℝ => kern k (p.1 / p.2) * g p.2 / p.2) :=
      (((ih.comp (measurable_fst.div measurable_snd)).mul (g_meas.comp measurable_snd)).div
        measurable_snd).stronglyMeasurable
    have := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ))) hF
    have e : kern (k+1) = fun x => ∫ y, kern k (x / y) * g y / y ∂(volume.restrict (Ioi (0:ℝ))) :=
      funext fun x => rfl
    rw [e]
    exact this.measurable

lemma kern_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kern k x := by
  induction k generalizing x with
  | zero => show 0 ≤ 2 * π * x * exp (-(π * x ^ 2)); positivity
  | succ k ih =>
    show 0 ≤ ∫ y in Ioi (0:ℝ), kern k (x / y) * g y / y
    refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
    have hy' : (0:ℝ) < y := hy
    have h1 := ih (div_nonneg hx hy'.le)
    have h2 : 0 ≤ g y := by unfold g; positivity
    positivity

lemma base {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => g x * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), g x * x ^ t = π ^ (-t/2) * Real.Gamma (1 + t/2) := by
  have e : ∀ x ∈ Ioi (0:ℝ), g x * x ^ t = (2 * π) * (x ^ (t + 1) * exp (-π * x ^ (2:ℝ))) := by
    intro x hx
    have hx' : (0:ℝ) < x := hx
    rw [Real.rpow_add_one hx'.ne', Real.rpow_two, g, neg_mul]
    ring
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := t + 1) (b := π)
    (by linarith) two_pos pi_pos
  constructor
  · exact IntegrableOn.congr_fun (Integrable.const_mul hi (2*π)) (fun x hx => (e x hx).symm)
      measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) pi_pos]
    have h1 : (t + 1 + 1) / 2 = 1 + t/2 := by ring
    have h2 : π ^ (-(t + 1 + 1) / 2) = π ^ (-t/2) * π⁻¹ := by
      rw [show -(t+1+1)/2 = -t/2 + (-1) by ring, Real.rpow_add pi_pos, Real.rpow_neg_one]
    rw [h1, h2]
    field_simp

lemma moments (k : ℕ) : ∀ t : ℝ, 0 < t →
    IntegrableOn (fun x => kern k x * x ^ t) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), kern k x * x ^ t = (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ (k+1) := by
  induction k with
  | zero =>
    intro t ht
    obtain ⟨h1, h2⟩ := base ht
    exact ⟨h1, by rw [pow_one]; exact h2⟩
  | succ k ih =>
    intro t ht
    obtain ⟨hiM, hvM⟩ := ih t ht
    set M := (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ (k+1) with hM
    obtain ⟨hb1, hb2⟩ := base ht
    set μ := volume.restrict (Ioi (0:ℝ)) with hμ
    set f : ℝ → ℝ → ℝ := fun x y => kern k (x / y) * g y / y * x ^ t with hf
    have inner : ∀ y : ℝ, 0 < y →
        Integrable (fun x => f x y) μ ∧ ∫ x, f x y ∂μ = M * (g y * y ^ t) := by
      intro y hy
      have hc : 0 < y⁻¹ := inv_pos.mpr hy
      obtain ⟨i1, v1⟩ := scaled hc hiM hvM
      have e : (fun x => f x y) = fun x => (g y / y) * (kern k (y⁻¹ * x) * x ^ t) := by
        funext x
        simp only [hf]
        rw [div_eq_inv_mul x y]
        ring
      rw [e]
      refine ⟨i1.const_mul _, ?_⟩
      rw [integral_const_mul, v1, Real.inv_rpow hy.le, inv_inv, Real.rpow_add_one hy.ne']
      field_simp
    have meas2 : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) := by
      apply Measurable.aestronglyMeasurable
      exact ((((kern_meas k).comp (measurable_fst.div measurable_snd)).mul
        (g_meas.comp measurable_snd)).div measurable_snd).mul (measurable_fst.pow_const t)
    have hint : Integrable (Function.uncurry f) (μ.prod μ) := by
      rw [integrable_prod_iff' meas2]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact (inner y hy).1
      · have hI : Integrable (fun y => M * (g y * y ^ t)) μ := hb1.const_mul M
        refine hI.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy' : (0:ℝ) < y := hy
        rw [← (inner y hy').2]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : (0:ℝ) < x := hx
        simp only [Function.uncurry_apply_pair]
        have h1 := kern_nonneg k (div_nonneg hx'.le hy'.le)
        have h2 : 0 ≤ g y := by unfold g; positivity
        have h3 : 0 ≤ f x y := by simp only [hf]; positivity
        exact (Real.norm_of_nonneg h3).symm
    have swap := integral_integral_swap hint
    have lhs : (fun x => ∫ y, f x y ∂μ) = fun x => kern (k+1) x * x ^ t := by
      funext x
      simp only [hf]
      rw [integral_mul_const]
      rfl
    have rhs : ∫ y, ∫ x, f x y ∂μ ∂μ = M * (π ^ (-t/2) * Real.Gamma (1 + t/2)) := by
      rw [← hb2, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => (inner y hy).2)
    refine ⟨?_, ?_⟩
    · have := hint.integral_prod_left
      rw [← lhs]
      exact this
    · calc ∫ x in Ioi (0:ℝ), kern (k+1) x * x ^ t = ∫ x, ∫ y, f x y ∂μ ∂μ := by rw [lhs]
        _ = ∫ y, ∫ x, f x y ∂μ ∂μ := swap
        _ = M * (π ^ (-t/2) * Real.Gamma (1 + t/2)) := rhs
        _ = (π ^ (-t/2) * Real.Gamma (1 + t/2)) ^ (k + 1 + 1) := by rw [hM, ← pow_succ]

end OMA.HeckeKernelMoments

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1.H1 :=
  fun k t ht => OMA.HeckeKernelMoments.moments k t ht
