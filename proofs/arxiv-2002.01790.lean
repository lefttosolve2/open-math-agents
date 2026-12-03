import OMAStatements.S_arxiv_2002_01790

namespace OMA.X_arxiv_2002_01790

open MeasureTheory ProbabilityTheory Real Set OMA.S_arxiv_2002_01790

noncomputable def absMean : ℝ := ∫ x, |x| ∂gaussianReal 0 1

lemma absMean_eq : absMean = 2 / sqrt (2 * π) := by
  let f (x : ℝ) := x * exp (-(1/2 : ℝ) * x^2)
  have half : (∫ x : ℝ in Ioi 0, f x) = 1 := by
    simpa [f, rpow_two, Gamma_one, rpow_neg_one] using
      integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1/2)
        (by norm_num) (by norm_num) (by norm_num)
  unfold absMean
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have density : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| = (sqrt (2 * π))⁻¹ * f |x| := by
    intro x
    simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one, smul_eq_mul, f, sq_abs]
    rw [show -(x^2)/2 = -(1/2 : ℝ)*x^2 by ring]
    ring
  simp_rw [density]
  rw [integral_const_mul, integral_comp_abs, half]
  ring

lemma absMean_sqrt : absMean * sqrt (π / 2) = 1 := by
  have hp : 0 < π / 2 := by positivity
  have heq : sqrt (2 * π) = 2 * sqrt (π / 2) := by
    rw [show 2 * π = 4 * (π / 2) by ring, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [absMean_eq, heq]
  field_simp [ne_of_gt (sqrt_pos.2 hp)]

lemma absMean_pos : 0 < absMean := by rw [absMean_eq]; positivity

lemma integral_abs_eval {I : Type*} [Fintype I] (i : I) :
    (∫ g : I → ℝ, |g i| ∂(Measure.pi fun _ : I ↦ gaussianReal 0 1)) = absMean := by
  exact integral_comp_eval (μ := fun _ : I ↦ gaussianReal 0 1) (i := i)
    continuous_abs.aestronglyMeasurable

lemma alpha_lower (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    (K : ℝ) (h : GaussianAlphaPlus F K) : sqrt (π / 2) ≤ K ∧ 1 < sqrt (π / 2) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h₁ := h 1 (fun _ _ ↦ x)
  simp only [Fin.sum_univ_one, norm_smul, norm_eq_abs, abs_mul] at h₁
  simp_rw [mul_assoc] at h₁
  let μ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
  change (∫ g : Fin 1 × Fin 1 → ℝ, |g (0,0)| * ‖x‖
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1)) ≤
    K * (∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), |p.1 0| * (|p.2 0| * ‖x‖) ∂(μ.prod μ)) at h₁
  rw [integral_mul_const, integral_abs_eval,
    integral_prod_mul (fun f : Fin 1 → ℝ ↦ |f 0|) (fun f : Fin 1 → ℝ ↦ |f 0| * ‖x‖),
    integral_mul_const, integral_abs_eval] at h₁
  have hl : absMean * ‖x‖ ≤ (K * absMean) * (absMean * ‖x‖) := by
    simpa only [mul_assoc] using h₁
  have hc : 1 ≤ K * absMean := (mul_le_mul_iff_left₀ (mul_pos absMean_pos hxpos)).mp
    (by simpa only [one_mul] using hl)
  refine ⟨?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ absMean_pos).mp
    rwa [mul_comm (sqrt (π / 2)) absMean, absMean_sqrt]
  · have hπ := Real.pi_gt_three
    have hlt : (1 : ℝ) < π / 2 := by linarith
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hlt

end OMA.X_arxiv_2002_01790

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := by
  exact OMA.X_arxiv_2002_01790.alpha_lower
