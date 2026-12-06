import OMAStatements.S_mo_125500
import Mathlib

/-!
# Proof of mo-125500

For `l > 0`, `f l x = 4√2 / (l√π) * exp(-l²/2) * sinh(2lx) * x * exp(-2x²)`:

1. Nonnegativity on `(0, ∞)`: for `x > 0` and `l > 0`, `sinh(2lx) ≥ 0` and every factor
   is nonnegative.
2. Integrability and integral: rewriting `sinh(2lx) = (exp(2lx) - exp(-2lx)) / 2` and
   completing the square in the exponents yields
   `f l x = (2√2 / (l√π)) * (g x + g (-x))` where `g x = x * exp(-2 * (x - l / 2) ^ 2)`.
   Since `|u| ≤ u² + 1 ≤ exp(u²)` gives `|u * exp(-2u²)| ≤ exp(-u²)`, `g` is integrable
   on `ℝ` by translation invariance, hence `f l` is integrable on `ℝ` and on `Set.Ioi 0`.
   By translation `u = x - l / 2`, oddness of `u ↦ u * exp(-2u²)`, and `integral_gaussian`,
   `∫ x, g x = (l / 2) * √(π / 2)`, so `∫ x, f l x = 2`. By evenness of `f l`,
   `∫ x in Set.Ioi 0, f l x = 1`.
-/

open Real MeasureTheory Set

namespace OMA_mo_125500

private lemma integrable_mul_exp_neg_two_sq :
    Integrable (fun u : ℝ => u * exp (-2 * u ^ 2)) := by
  have hint1 : Integrable (fun u : ℝ => exp (-1 * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine hint1.mono' ?_ (.of_forall fun u => ?_)
  · exact (continuous_id.mul (continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |u| ≤ u ^ 2 + 1 := by
      have hsq : (|u| - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
      have hab : |u| ^ 2 = u ^ 2 := sq_abs u
      linarith
    have h2 : |u| ≤ exp (u ^ 2) := h1.trans (add_one_le_exp (u ^ 2))
    calc
      |u| * exp (-2 * u ^ 2) ≤ exp (u ^ 2) * exp (-2 * u ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = exp (-1 * u ^ 2) := by
          rw [← Real.exp_add]
          ring_nf

private lemma integrable_g (l : ℝ) :
    Integrable (fun x : ℝ => x * exp (-2 * (x - l / 2) ^ 2)) := by
  have h1 : Integrable (fun x : ℝ => (x - l / 2) * exp (-2 * (x - l / 2) ^ 2)) :=
    integrable_mul_exp_neg_two_sq.comp_sub_right (l / 2)
  have h2 : Integrable (fun x : ℝ => (l / 2) * exp (-2 * (x - l / 2) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).comp_sub_right (l / 2)).const_mul
      (l / 2)
  have heq : (fun x : ℝ => x * exp (-2 * (x - l / 2) ^ 2)) =
      fun x : ℝ => (x - l / 2) * exp (-2 * (x - l / 2) ^ 2) +
        (l / 2) * exp (-2 * (x - l / 2) ^ 2) := by
    ext x
    ring
  rw [heq]
  exact h1.add h2

private lemma integral_g (l : ℝ) :
    ∫ x : ℝ, x * exp (-2 * (x - l / 2) ^ 2) = (l / 2) * √(π / 2) := by
  have hshift :
      ∫ x : ℝ, x * exp (-2 * (x - l / 2) ^ 2) =
        ∫ u : ℝ, (u + l / 2) * exp (-2 * u ^ 2) := by
    rw [← integral_sub_right_eq_self (fun u : ℝ => (u + l / 2) * exp (-2 * u ^ 2)) (l / 2)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    ring_nf
  rw [hshift]
  have heq : (fun u : ℝ => (u + l / 2) * exp (-2 * u ^ 2)) =
      fun u : ℝ => u * exp (-2 * u ^ 2) + (l / 2) * exp (-2 * u ^ 2) := by
    ext u
    ring
  rw [heq, integral_add integrable_mul_exp_neg_two_sq
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul (l / 2))]
  have hodd : ∫ u : ℝ, u * exp (-2 * u ^ 2) = 0 := by
    have hneg : ∫ u : ℝ, (-u) * exp (-2 * (-u) ^ 2) = ∫ u : ℝ, u * exp (-2 * u ^ 2) :=
      integral_neg_eq_self (fun u : ℝ => u * exp (-2 * u ^ 2)) volume
    have hsimp : (fun u : ℝ => (-u) * exp (-2 * (-u) ^ 2)) =
        fun u : ℝ => -(u * exp (-2 * u ^ 2)) := by
      ext u
      ring_nf
    rw [hsimp, integral_neg] at hneg
    linarith
  rw [hodd, zero_add, integral_const_mul, integral_gaussian (2 : ℝ)]

private lemma f_eq_g (l x : ℝ) :
    OMA.S_mo_125500.f l x =
      (2 * √2 / (l * √π)) *
        (x * exp (-2 * (x - l / 2) ^ 2) + (-x) * exp (-2 * (-x - l / 2) ^ 2)) := by
  rw [OMA.S_mo_125500.f, Real.sinh_eq]
  have hexp1 : exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2) =
      exp (-2 * (x - l / 2) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexp2 : exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2) =
      exp (-2 * (-x - l / 2) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) *
        ((exp (2 * l * x) - exp (-(2 * l * x))) / 2) * x * exp (-2 * x ^ 2)
      = (2 * √2 / (l * √π)) *
          (x * (exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2)) +
           (-x) * (exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2))) := by
          ring
    _ = (2 * √2 / (l * √π)) *
          (x * exp (-2 * (x - l / 2) ^ 2) + (-x) * exp (-2 * (-x - l / 2) ^ 2)) := by
          rw [hexp1, hexp2]

private lemma f_even (l x : ℝ) : OMA.S_mo_125500.f l (-x) = OMA.S_mo_125500.f l x := by
  rw [OMA.S_mo_125500.f, OMA.S_mo_125500.f]
  have hsinh : sinh (2 * l * (-x)) = -sinh (2 * l * x) := by
    rw [show 2 * l * (-x) = -(2 * l * x) by ring, Real.sinh_neg]
  rw [hsinh]
  ring_nf

end OMA_mo_125500

theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [OMA.S_mo_125500.f]
    have hsinh : 0 ≤ Real.sinh (2 * l * x) := Real.sinh_nonneg_iff.mpr (by positivity)
    have hpi : 0 ≤ √Real.pi := Real.sqrt_nonneg _
    have h2 : 0 ≤ √2 := Real.sqrt_nonneg _
    have hexp1 : 0 ≤ Real.exp (-(1 / 2) * l ^ 2) := (Real.exp_pos _).le
    have hexp2 : 0 ≤ Real.exp (-2 * x ^ 2) := (Real.exp_pos _).le
    positivity
  · have hg1 : Integrable (fun x : ℝ => x * Real.exp (-2 * (x - l / 2) ^ 2)) :=
      OMA_mo_125500.integrable_g l
    have hg2 : Integrable (fun x : ℝ => (-x) * Real.exp (-2 * (-x - l / 2) ^ 2)) :=
      hg1.comp_neg
    have hf_int : Integrable (OMA.S_mo_125500.f l) := by
      have heq : OMA.S_mo_125500.f l = fun x : ℝ =>
          (2 * √2 / (l * √Real.pi)) *
            (x * Real.exp (-2 * (x - l / 2) ^ 2) +
              (-x) * Real.exp (-2 * (-x - l / 2) ^ 2)) := by
        ext x
        exact OMA_mo_125500.f_eq_g l x
      rw [heq]
      exact (hg1.add hg2).const_mul _
    exact hf_int.integrableOn
  · have hg1 : Integrable (fun x : ℝ => x * Real.exp (-2 * (x - l / 2) ^ 2)) :=
      OMA_mo_125500.integrable_g l
    have hg2 : Integrable (fun x : ℝ => (-x) * Real.exp (-2 * (-x - l / 2) ^ 2)) :=
      hg1.comp_neg
    have hf_int : Integrable (OMA.S_mo_125500.f l) := by
      have heq : OMA.S_mo_125500.f l = fun x : ℝ =>
          (2 * √2 / (l * √Real.pi)) *
            (x * Real.exp (-2 * (x - l / 2) ^ 2) +
              (-x) * Real.exp (-2 * (-x - l / 2) ^ 2)) := by
        ext x
        exact OMA_mo_125500.f_eq_g l x
      rw [heq]
      exact (hg1.add hg2).const_mul _
    have htotal : ∫ x : ℝ, OMA.S_mo_125500.f l x = 2 := by
      have heq : OMA.S_mo_125500.f l = fun x : ℝ =>
          (2 * √2 / (l * √Real.pi)) *
            (x * Real.exp (-2 * (x - l / 2) ^ 2) +
              (-x) * Real.exp (-2 * (-x - l / 2) ^ 2)) := by
        ext x
        exact OMA_mo_125500.f_eq_g l x
      rw [heq, integral_const_mul, integral_add hg1 hg2]
      have hneg :
          ∫ x : ℝ, (-x) * Real.exp (-2 * (-x - l / 2) ^ 2) =
            ∫ x : ℝ, x * Real.exp (-2 * (x - l / 2) ^ 2) :=
        integral_neg_eq_self (fun x : ℝ => x * Real.exp (-2 * (x - l / 2) ^ 2)) volume
      rw [hneg, OMA_mo_125500.integral_g l, Real.sqrt_div Real.pi_pos.le]
      have hsq2 : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hsqpi : √Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
      field_simp [hl.ne', hsq2, hsqpi]
      norm_num
    have hsplit : ∫ x : ℝ, OMA.S_mo_125500.f l x =
        (∫ x in Set.Iic (0 : ℝ), OMA.S_mo_125500.f l x) +
          ∫ x in Set.Ioi (0 : ℝ), OMA.S_mo_125500.f l x := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn
    have hsymm :
        ∫ x in Set.Ioi (0 : ℝ), OMA.S_mo_125500.f l x =
          ∫ x in Set.Iic (0 : ℝ), OMA.S_mo_125500.f l x := by
      rw [← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self ((Set.Ioi (0 : ℝ)).indicator (OMA.S_mo_125500.f l)) volume]
      have hind :
          (fun x : ℝ => (Set.Ioi (0 : ℝ)).indicator (OMA.S_mo_125500.f l) (-x)) =
            (Set.Iio (0 : ℝ)).indicator (OMA.S_mo_125500.f l) := by
        ext x
        by_cases hx : x < 0
        · have hx' : 0 < -x := by linarith
          simp [Set.indicator_of_mem, hx, hx', OMA_mo_125500.f_even l x]
        · have hx' : ¬ (0 < -x) := by linarith
          simp [Set.indicator_of_notMem, hx, hx']
      rw [hind, integral_indicator measurableSet_Iio]
      exact setIntegral_congr_set Iio_ae_eq_Iic
    linarith
