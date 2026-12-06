import OMAStatements.S_mo_125500
import Mathlib

/-!
`2 sinh(2λx) x e^{-2x²} = x e^{-2x²+2λx} - x e^{-2x²-2λx}`; completing the square and
`integral_gaussian` give `∫_ℝ x e^{-2x²+cx} = e^{c²/8} (c/4) √(π/2)`, and evenness
(`integral_comp_abs`) halves the integral over `ℝ`. Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_125500

open Real MeasureTheory OMA.S_mo_125500

noncomputable def E (c x : ℝ) : ℝ := x * exp (-2 * x ^ 2 + c * x)

lemma E_shift (c y : ℝ) : E c (y + c / 4) =
    exp (c ^ 2 / 8) * (y * exp (-2 * y ^ 2)) + exp (c ^ 2 / 8) * (c / 4) * exp (-2 * y ^ 2) := by
  unfold E
  have : -2 * (y + c / 4) ^ 2 + c * (y + c / 4) = c ^ 2 / 8 + (-2 * y ^ 2) := by ring
  rw [this, exp_add]; ring

lemma int_shift (c : ℝ) : Integrable (fun y => E c (y + c / 4)) := by
  have h1 := (integrable_mul_exp_neg_mul_sq (b := 2) (by norm_num)).const_mul (exp (c ^ 2 / 8))
  have h2 := (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).const_mul
    (exp (c ^ 2 / 8) * (c / 4))
  refine (h1.add h2).congr (Filter.Eventually.of_forall (fun y => ?_))
  simp only [Pi.add_apply]
  rw [E_shift]

lemma int_E (c : ℝ) : Integrable (E c) := by
  have := (int_shift c).comp_sub_right (c / 4)
  simpa using this

lemma odd_zero : ∫ y : ℝ, y * exp (-2 * y ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y * exp (-2 * y ^ 2)) volume
  have h' : (fun y : ℝ => -y * exp (-2 * (-y) ^ 2)) = fun y => -(y * exp (-2 * y ^ 2)) := by
    funext y; rw [neg_sq]; ring
  rw [h', integral_neg] at h
  linarith

lemma integral_E (c : ℝ) : ∫ x, E c x = exp (c ^ 2 / 8) * (c / 4) * √(π / 2) := by
  rw [← integral_add_right_eq_self (E c) (c / 4)]
  simp only [E_shift]
  have h1 := (integrable_mul_exp_neg_mul_sq (b := 2) (by norm_num)).const_mul (exp (c ^ 2 / 8))
  have h2 := (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).const_mul
    (exp (c ^ 2 / 8) * (c / 4))
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, odd_zero, integral_gaussian]
  ring

lemma f_eq (l x : ℝ) : f l x =
    (4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) / 2) * (E (2 * l) x - E (-(2 * l)) x) := by
  unfold f E
  rw [Real.sinh_eq]
  have e1 : exp (-2 * x ^ 2 + 2 * l * x) = exp (2 * l * x) * exp (-2 * x ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-2 * x ^ 2 + -(2 * l) * x) = exp (-(2 * l * x)) * exp (-2 * x ^ 2) := by
    rw [← exp_add]; congr 1; ring
  rw [e1, e2]; ring

lemma f_even (l x : ℝ) : f l (-x) = f l x := by
  unfold f
  rw [show 2 * l * -x = -(2 * l * x) by ring, Real.sinh_neg, neg_sq]
  ring

lemma f_abs (l x : ℝ) : f l |x| = f l x := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, f_even]

end OMA.P_mo_125500

open OMA.P_mo_125500 OMA.S_mo_125500 Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  have hl0 : l ≠ 0 := hl.ne'
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hpi0 : √π ≠ 0 := hpi.ne'
  have hint : Integrable (f l) := by
    have := ((int_E (2 * l)).sub (int_E (-(2 * l)))).const_mul
      (4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) / 2)
    refine this.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [Pi.sub_apply]
    rw [f_eq]
  refine ⟨?_, hint.integrableOn, ?_⟩
  · intro x hx
    unfold f
    have hs : 0 < sinh (2 * l * x) := Real.sinh_pos_iff.2 (by positivity)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hs.le) hx.le) (exp_pos _).le
  · have h1 : ∫ x, f l x = 2 * ∫ x in Set.Ioi 0, f l x := by
      rw [← integral_comp_abs]
      simp only [f_abs]
    have h2 : ∫ x, f l x = (4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) / 2) *
        (exp ((2 * l) ^ 2 / 8) * ((2 * l) / 4) * √(π / 2) -
          exp ((-(2 * l)) ^ 2 / 8) * ((-(2 * l)) / 4) * √(π / 2)) := by
      simp only [f_eq]
      rw [integral_const_mul, integral_sub (int_E _) (int_E _), integral_E, integral_E]
    have hs : √2 * √(π / 2) = √π := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hexp : exp (-(1 / 2) * l ^ 2) * exp ((2 * l) ^ 2 / 8) = 1 := by
      rw [← exp_add]
      have : -(1 / 2) * l ^ 2 + (2 * l) ^ 2 / 8 = 0 := by ring
      rw [this, exp_zero]
    have h3 : ∫ x in Set.Ioi 0, f l x = (∫ x, f l x) / 2 := by linarith
    rw [h3, h2, neg_sq]
    have h4 : (4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) / 2) *
        (exp ((2 * l) ^ 2 / 8) * ((2 * l) / 4) * √(π / 2) -
          exp ((2 * l) ^ 2 / 8) * ((-(2 * l)) / 4) * √(π / 2)) / 2 =
        (√2 * √(π / 2)) * (exp (-(1 / 2) * l ^ 2) * exp ((2 * l) ^ 2 / 8)) / √π := by
      field_simp
      ring
    rw [h4, hs, hexp, mul_one, div_self hpi0]
