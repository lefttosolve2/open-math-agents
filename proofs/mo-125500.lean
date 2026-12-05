import OMAStatements.S_mo_125500
import Mathlib

namespace Mo125500

open Real MeasureTheory

noncomputable def k (l u : ℝ) : ℝ := (u + l / 2) * exp (-2 * u ^ 2)

noncomputable def h (l x : ℝ) : ℝ := x * exp (-2 * x ^ 2 + 2 * l * x)

lemma h_eq (l x : ℝ) : h l x = exp (l ^ 2 / 2) * k l (x - l / 2) := by
  unfold h k
  rw [show x - l / 2 + l / 2 = x by ring, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

lemma k_integrable (l : ℝ) : Integrable (k l) := by
  have h1 := integrable_mul_exp_neg_mul_sq (b := 2) (by norm_num)
  have h2 := (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).const_mul (l / 2)
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [k, Pi.add_apply]
  ring

lemma k_integral (l : ℝ) : ∫ u, k l u = l / 2 * √(π / 2) := by
  have h1 := integrable_mul_exp_neg_mul_sq (b := 2) (by norm_num)
  have h2 := (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).const_mul (l / 2)
  have hodd : ∫ u : ℝ, u * exp (-2 * u ^ 2) = 0 := by
    have e := integral_neg_eq_self (fun u : ℝ => u * exp (-2 * u ^ 2)) volume
    have e2 : (fun u : ℝ => -u * exp (-2 * (-u) ^ 2)) = fun u => -(u * exp (-2 * u ^ 2)) := by
      funext u
      rw [neg_sq]
      ring
    rw [e2, integral_neg] at e
    linarith
  have e3 : k l = fun u => u * exp (-2 * u ^ 2) + l / 2 * exp (-2 * u ^ 2) := by
    funext u
    simp only [k]
    ring
  rw [e3, integral_add h1 h2, hodd, integral_const_mul, integral_gaussian, zero_add]

lemma h_integrable (l : ℝ) : Integrable (h l) := by
  have := ((k_integrable l).comp_sub_right (l / 2)).const_mul (exp (l ^ 2 / 2))
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [h_eq]

lemma h_integral (l : ℝ) : ∫ x, h l x = exp (l ^ 2 / 2) * (l / 2 * √(π / 2)) := by
  have e : h l = fun x => exp (l ^ 2 / 2) * k l (x - l / 2) := funext (h_eq l)
  rw [e, integral_const_mul, integral_sub_right_eq_self (k l) (l / 2), k_integral]

lemma f_eq (l x : ℝ) : OMA.S_mo_125500.f l x =
    (2 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2)) * (h l x + h l (-x)) := by
  unfold OMA.S_mo_125500.f h
  rw [Real.sinh_eq, neg_sq, mul_neg, Real.exp_add, Real.exp_add]
  ring

end Mo125500

open Real MeasureTheory Mo125500

theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · unfold OMA.S_mo_125500.f
    have hs : 0 ≤ sinh (2 * l * x) := Real.sinh_nonneg_iff.mpr (by positivity)
    positivity
  · have hint : Integrable (OMA.S_mo_125500.f l) := by
      have := ((h_integrable l).add (h_integrable l).comp_neg).const_mul
        (2 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [f_eq, Pi.add_apply]
    exact hint.integrableOn
  · have e : OMA.S_mo_125500.f l = fun x =>
        (2 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2)) * (h l x + h l (-x)) := funext (f_eq l)
    rw [e, integral_const_mul,
      integral_add (h_integrable l).integrableOn (h_integrable l).comp_neg.integrableOn,
      integral_comp_neg_Ioi, neg_zero, add_comm,
      intervalIntegral.integral_Iic_add_Ioi (h_integrable l).integrableOn
        (h_integrable l).integrableOn, h_integral]
    have h1 : exp (-(1 / 2) * l ^ 2) * exp (l ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show -(1 / 2) * l ^ 2 + l ^ 2 / 2 = 0 by ring, Real.exp_zero]
    have h2 : √(π / 2) = √π / √2 := Real.sqrt_div pi_pos.le 2
    have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
    have h2' : (0 : ℝ) < √2 := by positivity
    calc 2 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) * (exp (l ^ 2 / 2) * (l / 2 * √(π / 2)))
        = (exp (-(1 / 2) * l ^ 2) * exp (l ^ 2 / 2)) *
            (2 * √2 / (l * √π) * (l / 2 * (√π / √2))) := by rw [h2]; ring
      _ = 1 := by rw [h1, one_mul]; field_simp
