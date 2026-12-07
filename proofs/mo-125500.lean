import OMAStatements.S_mo_125500
import Mathlib

namespace OMA.S_mo_125500.Proof

open Real MeasureTheory Set

private lemma f_eq_shifted (l x : ℝ) :
    f l x = (2 * √2 / (l * √π)) *
      (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) := by
  unfold f
  rw [Real.sinh_eq]
  have he1 : exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2) =
      exp (-2 * (x - l / 2) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have he2 : exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2) =
      exp (-2 * (x + l / 2) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) *
        ((exp (2 * l * x) - exp (-(2 * l * x))) / 2) * x * exp (-2 * x ^ 2)
      = 2 * √2 / (l * √π) *
          (x * (exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2)) -
           x * (exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2))) := by ring
    _ = 2 * √2 / (l * √π) *
          (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) := by
        rw [he1, he2]

private lemma f_even (l x : ℝ) : f l (-x) = f l x := by
  unfold f
  have h1 : 2 * l * -x = -(2 * l * x) := by ring
  rw [h1, Real.sinh_neg]
  have h2 : -2 * (-x) ^ 2 = -2 * x ^ 2 := by ring
  rw [h2]
  ring

private lemma integrable_mul_exp_neg_two_sq :
    Integrable (fun u : ℝ => u * exp (-2 * u ^ 2)) := by
  have hdom : Integrable (fun u : ℝ => exp (-1 * u ^ 2)) :=
    integrable_exp_neg_mul_sq zero_lt_one
  refine hdom.mono' (by fun_prop : Continuous (fun u : ℝ => u * exp (-2 * u ^ 2))).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hle1 : |u| ≤ u ^ 2 + 1 := by
    have hsq : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs u]
  have hle2 : u ^ 2 + 1 ≤ exp (u ^ 2) := Real.add_one_le_exp (u ^ 2)
  have hmul : |u| * exp (-2 * u ^ 2) ≤ exp (u ^ 2) * exp (-2 * u ^ 2) :=
    mul_le_mul_of_nonneg_right (hle1.trans hle2) (le_of_lt (Real.exp_pos _))
  refine hmul.trans_eq ?_
  rw [← Real.exp_add]
  congr 1; ring

private lemma integral_mul_exp_neg_two_sq :
    ∫ u : ℝ, u * exp (-2 * u ^ 2) = 0 := by
  have A : MeasurableEmbedding fun x : ℝ => -x :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hneg : ∫ u : ℝ, (-u) * exp (-2 * (-u) ^ 2) = ∫ u : ℝ, u * exp (-2 * u ^ 2) := by
    have h := A.integral_map (μ := (volume : Measure ℝ)) (fun u : ℝ => u * exp (-2 * u ^ 2))
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h
    exact h.symm
  have hneg2 : (fun u : ℝ => (-u) * exp (-2 * (-u) ^ 2)) =
      fun u : ℝ => -(u * exp (-2 * u ^ 2)) := by
    funext u
    have hsq : (-u) ^ 2 = u ^ 2 := neg_sq u
    rw [hsq]; ring
  rw [hneg2, integral_neg] at hneg
  linarith

private lemma integrable_shifted (c : ℝ) :
    Integrable (fun x : ℝ => x * exp (-2 * (x - c) ^ 2)) := by
  have h1 : Integrable (fun u : ℝ => u * exp (-2 * u ^ 2)) := integrable_mul_exp_neg_two_sq
  have h2 : Integrable (fun u : ℝ => c * exp (-2 * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul c
  have hadd : Integrable (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) := by
    have heq : (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) =
        (fun u : ℝ => u * exp (-2 * u ^ 2)) + (fun u : ℝ => c * exp (-2 * u ^ 2)) := by
      funext u; simp; ring
    rw [heq]
    exact h1.add h2
  have hcomp := hadd.comp_sub_right c
  have heq2 : (fun x : ℝ => ((x - c) + c) * exp (-2 * (x - c) ^ 2)) =
      fun x : ℝ => x * exp (-2 * (x - c) ^ 2) := by
    funext x; simp
  simpa [heq2] using hcomp

private lemma integral_shifted (c : ℝ) :
    ∫ x : ℝ, x * exp (-2 * (x - c) ^ 2) = c * √(π / 2) := by
  have hrew : (fun x : ℝ => x * exp (-2 * (x - c) ^ 2)) =
      fun x : ℝ => ((x - c) + c) * exp (-2 * (x - c) ^ 2) := by
    funext x; ring
  rw [hrew, integral_sub_right_eq_self (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) c]
  have hsplit : (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) =
      fun u : ℝ => u * exp (-2 * u ^ 2) + c * exp (-2 * u ^ 2) := by
    funext u; ring
  rw [hsplit, integral_add integrable_mul_exp_neg_two_sq
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul c),
    integral_mul_exp_neg_two_sq, zero_add, integral_const_mul, integral_gaussian]

end OMA.S_mo_125500.Proof

open Real MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  have hnonneg : ∀ x : ℝ, 0 < x → 0 ≤ OMA.S_mo_125500.f l x := by
    intro x hx
    unfold OMA.S_mo_125500.f
    have hsinh : 0 ≤ sinh (2 * l * x) := Real.sinh_nonneg_iff.mpr (by positivity)
    positivity
  have hrew : OMA.S_mo_125500.f l = fun x : ℝ =>
      (2 * √2 / (l * √π)) *
        (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x - (-(l / 2))) ^ 2)) := by
    funext x
    rw [OMA.S_mo_125500.Proof.f_eq_shifted]
    congr 2
    congr 2
    ring
  have hint_all : Integrable (OMA.S_mo_125500.f l) := by
    rw [hrew]
    exact ((OMA.S_mo_125500.Proof.integrable_shifted (l / 2)).sub
      (OMA.S_mo_125500.Proof.integrable_shifted (-(l / 2)))).const_mul _
  refine ⟨hnonneg, hint_all.integrableOn, ?_⟩
  have htot : ∫ x : ℝ, OMA.S_mo_125500.f l x = 2 := by
    rw [hrew, integral_const_mul,
      integral_sub (OMA.S_mo_125500.Proof.integrable_shifted (l / 2))
        (OMA.S_mo_125500.Proof.integrable_shifted (-(l / 2))),
      OMA.S_mo_125500.Proof.integral_shifted (l / 2),
      OMA.S_mo_125500.Proof.integral_shifted (-(l / 2))]
    have hsqrt : √(π / 2) = √π / √2 := Real.sqrt_div (le_of_lt Real.pi_pos) 2
    rw [hsqrt]
    have hpi : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have h2 : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hlne : l ≠ 0 := ne_of_gt hl
    field_simp
    ring
  have habs : (fun x : ℝ => OMA.S_mo_125500.f l |x|) = OMA.S_mo_125500.f l := by
    funext x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, OMA.S_mo_125500.Proof.f_even]
  have htwo : ∫ x : ℝ, OMA.S_mo_125500.f l x = 2 * ∫ x in Ioi (0 : ℝ), OMA.S_mo_125500.f l x := by
    conv_lhs => rw [← habs]
    exact integral_comp_abs
  linarith
