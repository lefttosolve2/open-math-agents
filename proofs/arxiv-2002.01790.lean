import OMAStatements.S_arxiv_2002_01790
import Mathlib

/-!
A lower bound for the constant in the Gaussian property (α+) of arXiv:2002.01790: `K ≥ √(π/2)`.

Test the property with `n = 1` and a single nonzero vector `v`. The product measures over the
one-point index types are copies of the standard Gaussian (`measurePreserving_funUnique`), so the
left side is `‖v‖ E|g|` and the right side is `K ‖v‖ (E|g|)²`. Since
`E|g| = 2 (2π)^(-1/2) ∫_0^∞ x exp(-x²/2) dx = √(2/π)` (`abs_moment`), this gives `1 ≤ K √(2/π)`,
that is `√(π/2) ≤ K`. Finally `π/2 > 1`.
-/

namespace AX200201790

open MeasureTheory ProbabilityTheory

theorem half_line : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(x ^ 2) / 2) = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hval : (1 / 2 : ℝ) ^ (-((1 : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((1 : ℝ) + 1) / 2) = 1 := by
    have e1 : (-((1 : ℝ) + 1) / 2) = -1 := by norm_num
    have e2 : (((1 : ℝ) + 1) / 2) = 1 := by norm_num
    rw [e1, e2, Real.Gamma_one, Real.rpow_neg_one]
    norm_num
  rw [← hval, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  simp only [Real.rpow_one, Real.rpow_two]
  congr 2
  ring

/-- The first absolute moment of the standard Gaussian. -/
theorem abs_moment : ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(|x| ^ 2) / 2)) := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, sq_abs]
    ring
  have hc : ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(|x| ^ 2) / 2)) =
      2 * ∫ x in Set.Ioi (0 : ℝ), (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(x ^ 2) / 2)) :=
    integral_comp_abs (f := fun y => (Real.sqrt (2 * Real.pi))⁻¹ * (y * Real.exp (-(y ^ 2) / 2)))
  rw [e, hc, integral_const_mul, half_line]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  nlinarith

theorem bound (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] (K : ℝ)
    (h : OMA.S_arxiv_2002_01790.GaussianAlphaPlus F K) : Real.sqrt (Real.pi / 2) ≤ K := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 := h 1 (fun _ _ => v)
  have hval : ∫ y : ℝ, |y| * ‖v‖ ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) * ‖v‖ := by
    rw [integral_mul_const, abs_moment]
  let hU : Unique (Fin 1 × Fin 1) := Unique.mk' _
  have hL : ∫ g, ‖∑ i, ∑ j, g (i, j) • (fun _ _ => v : Fin 1 → Fin 1 → F) i j‖
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) =
      Real.sqrt (2 / Real.pi) * ‖v‖ := by
    have e : (fun g : Fin 1 × Fin 1 → ℝ =>
        ‖∑ i, ∑ j, g (i, j) • (fun _ _ => v : Fin 1 → Fin 1 → F) i j‖) =
        fun g => |MeasurableEquiv.funUnique (Fin 1 × Fin 1) ℝ g| * ‖v‖ := by
      funext g
      have hd : (default : Fin 1 × Fin 1) = (0, 0) := Subsingleton.elim _ _
      show ‖∑ i, ∑ j, g (i, j) • v‖ = |g default| * ‖v‖
      rw [hd]
      simp [norm_smul]
    have hk := (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1 × Fin 1)).integral_comp'
      (fun x : ℝ => |x| * ‖v‖)
    rw [hval] at hk
    rw [e]
    convert hk
  have hR : ∫ p, ‖∑ i, ∑ j, (p.1 i * p.2 j) • (fun _ _ => v : Fin 1 → Fin 1 → F) i j‖
      ∂((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)) =
      Real.sqrt (2 / Real.pi) * (Real.sqrt (2 / Real.pi) * ‖v‖) := by
    have e : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
        ‖∑ i, ∑ j, (p.1 i * p.2 j) • (fun _ _ => v : Fin 1 → Fin 1 → F) i j‖) =
        fun p => |MeasurableEquiv.funUnique (Fin 1) ℝ p.1| *
          (|MeasurableEquiv.funUnique (Fin 1) ℝ p.2| * ‖v‖) := by
      funext p
      show ‖∑ i, ∑ j, (p.1 i * p.2 j) • v‖ = |p.1 default| * (|p.2 default| * ‖v‖)
      simp [norm_smul, mul_assoc]
    have hp := integral_prod_mul (μ := Measure.pi fun _ : Fin 1 => gaussianReal 0 1)
      (ν := Measure.pi fun _ : Fin 1 => gaussianReal 0 1)
      (fun g : Fin 1 → ℝ => |MeasurableEquiv.funUnique (Fin 1) ℝ g|)
      (fun g : Fin 1 → ℝ => |MeasurableEquiv.funUnique (Fin 1) ℝ g| * ‖v‖)
    have hk1 := (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).integral_comp'
      (fun x : ℝ => |x|)
    rw [abs_moment] at hk1
    have hk2 := (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).integral_comp'
      (fun x : ℝ => |x| * ‖v‖)
    rw [hval] at hk2
    rw [e, hp]
    refine congrArg₂ (· * ·) ?_ ?_
    · convert hk1
      rfl
    · convert hk2
      rfl
  rw [hL, hR] at h1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm0 : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs0 : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  have hsm : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have e : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
    rw [e, Real.sqrt_one]
  have hKm : 1 ≤ K * Real.sqrt (2 / Real.pi) := by
    have hpos : 0 < Real.sqrt (2 / Real.pi) * ‖v‖ := mul_pos hm0 hv0
    have h2 : 1 * (Real.sqrt (2 / Real.pi) * ‖v‖) ≤
        (K * Real.sqrt (2 / Real.pi)) * (Real.sqrt (2 / Real.pi) * ‖v‖) := by
      calc 1 * (Real.sqrt (2 / Real.pi) * ‖v‖) = Real.sqrt (2 / Real.pi) * ‖v‖ := one_mul _
        _ ≤ K * (Real.sqrt (2 / Real.pi) * (Real.sqrt (2 / Real.pi) * ‖v‖)) := h1
        _ = (K * Real.sqrt (2 / Real.pi)) * (Real.sqrt (2 / Real.pi) * ‖v‖) := by ring
    exact le_of_mul_le_mul_right h2 hpos
  calc Real.sqrt (Real.pi / 2) = Real.sqrt (Real.pi / 2) * 1 := (mul_one _).symm
    _ ≤ Real.sqrt (Real.pi / 2) * (K * Real.sqrt (2 / Real.pi)) :=
        mul_le_mul_of_nonneg_left hKm hs0
    _ = K * (Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi)) := by ring
    _ = K := by rw [hsm, mul_one]

theorem one_lt : 1 < Real.sqrt (Real.pi / 2) := by
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith [Real.pi_gt_three]

end AX200201790

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := by
  intro F _ _ _ K h
  exact ⟨AX200201790.bound F K h, AX200201790.one_lt⟩
