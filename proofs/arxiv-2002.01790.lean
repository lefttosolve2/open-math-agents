import OMAStatements.S_arxiv_2002_01790
import Mathlib

open MeasureTheory ProbabilityTheory
open OMA.S_arxiv_2002_01790

theorem OMA.absMoment : ∫ x, |x| ∂(gaussianReal 0 1) = 2 * (√(2 * Real.pi))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h7 := integral_comp_abs
    (f := fun y : ℝ => (√(2 * Real.pi))⁻¹ * (y * Real.exp (-(1 / 2) * y ^ 2)))
  have h1 : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x : ℝ => (√(2 * Real.pi))⁻¹ * (|x| * Real.exp (-(1 / 2) * |x| ^ 2)) := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    have h2 : -x ^ 2 / 2 = -(1 / 2) * x ^ 2 := by ring
    rw [h2]
    ring
  have h4 : ∫ y in Set.Ioi (0:ℝ), y * Real.exp (-(1 / 2) * y ^ 2) = 1 := by
    have h5 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have h6 : ∫ y in Set.Ioi (0:ℝ), y * Real.exp (-(1 / 2) * y ^ 2) =
        ∫ y in Set.Ioi (0:ℝ), y ^ (1:ℝ) * Real.exp (-(1 / 2) * y ^ (2:ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      simp only [Real.rpow_one, Real.rpow_two]
    rw [h6, h5]
    have e1 : (-(1 + 1) / 2 : ℝ) = -1 := by norm_num
    have e2 : ((1 + 1) / 2 : ℝ) = 1 := by norm_num
    rw [e1, e2, Real.Gamma_one, Real.rpow_neg_one]
    norm_num
  have h3 : ∫ y in Set.Ioi (0:ℝ), (√(2 * Real.pi))⁻¹ * (y * Real.exp (-(1 / 2) * y ^ 2)) =
      (√(2 * Real.pi))⁻¹ := by
    rw [integral_const_mul, h4, mul_one]
  rw [h1, h7, h3]

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := by
  intro F _ _ _ K hK
  have hpi : (1:ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h1lt : 1 < Real.sqrt (Real.pi / 2) := by
    rw [Real.lt_sqrt (by norm_num), one_pow]
    exact hpi
  refine ⟨?_, h1lt⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hK 1 (fun _ _ => x)
  have hev : ∫ g : Fin 1 × Fin 1 → ℝ, |g (0, 0)|
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) = ∫ t, |t| ∂(gaussianReal 0 1) :=
    integral_comp_eval (μ := fun _ : Fin 1 × Fin 1 => gaussianReal 0 1)
      (i := ((0 : Fin 1), (0 : Fin 1))) (f := fun t : ℝ => |t|)
      continuous_abs.aestronglyMeasurable
  have hev1 : ∫ a : Fin 1 → ℝ, |a 0| ∂(Measure.pi fun _ : Fin 1 => gaussianReal 0 1) =
      ∫ t, |t| ∂(gaussianReal 0 1) :=
    integral_comp_eval (μ := fun _ : Fin 1 => gaussianReal 0 1) (i := (0 : Fin 1))
      (f := fun t : ℝ => |t|) continuous_abs.aestronglyMeasurable
  have hL : ∫ g : Fin 1 × Fin 1 → ℝ, ‖∑ i : Fin 1, ∑ j : Fin 1, g (i, j) • x‖
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) =
      (2 * (√(2 * Real.pi))⁻¹) * ‖x‖ := by
    have e : ∀ g : Fin 1 × Fin 1 → ℝ,
        ‖∑ i : Fin 1, ∑ j : Fin 1, g (i, j) • x‖ = |g (0, 0)| * ‖x‖ := by
      intro g
      simp [norm_smul]
    simp_rw [e]
    rw [integral_mul_const, hev, OMA.absMoment]
  have hR : ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), ‖∑ i : Fin 1, ∑ j : Fin 1, (p.1 i * p.2 j) • x‖
      ∂((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)) =
      (2 * (√(2 * Real.pi))⁻¹) * (2 * (√(2 * Real.pi))⁻¹) * ‖x‖ := by
    have e : ∀ p : (Fin 1 → ℝ) × (Fin 1 → ℝ),
        ‖∑ i : Fin 1, ∑ j : Fin 1, (p.1 i * p.2 j) • x‖ = |p.1 0| * |p.2 0| * ‖x‖ := by
      intro p
      simp [norm_smul, abs_mul]
    simp_rw [e]
    rw [integral_mul_const,
      integral_prod_mul (fun a : Fin 1 → ℝ => |a 0|) (fun b : Fin 1 → ℝ => |b 0|),
      hev1, OMA.absMoment]
  have h' : (2 * (√(2 * Real.pi))⁻¹) * ‖x‖ ≤
      K * ((2 * (√(2 * Real.pi))⁻¹) * (2 * (√(2 * Real.pi))⁻¹) * ‖x‖) :=
    le_of_eq_of_le hL.symm (le_of_le_of_eq h (congrArg (fun t => K * t) hR))
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (Real.pi / 2) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; linarith
  have hsqrt : √(2 * Real.pi) = 2 * s := by
    rw [hs, show 2 * Real.pi = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hc : 2 * (√(2 * Real.pi))⁻¹ = s⁻¹ := by
    rw [hsqrt]
    field_simp
  rw [hc] at h'
  rw [← hs]
  have h2 := mul_le_mul_of_nonneg_left h' (mul_pos hspos hspos).le
  have h3 : s * s * (s⁻¹ * ‖x‖) = s * ‖x‖ := by field_simp
  have h4 : s * s * (K * (s⁻¹ * s⁻¹ * ‖x‖)) = K * ‖x‖ := by field_simp
  rw [h3, h4] at h2
  exact le_of_mul_le_mul_right h2 hxn
