import OMAStatements.S_mo_125500
import Mathlib

-- With `h x = x e^(-2x²) e^(2λx)`, `x e^(-2x²) sinh(2λx) = (h x + h (-x)) / 2`, so
-- `∫_(0,∞) = (1/2) ∫_ℝ h`. Completing the square, `h x = k (x - λ/2)` with
-- `k u = (u + λ/2) e^(-2u²) e^(λ²/2)`, and `∫ k = e^(λ²/2) (λ/2) √(π/2)`.

namespace OMA.P125500

open Real MeasureTheory OMA.S_mo_125500

noncomputable def k (l u : ℝ) : ℝ := (u * exp (-2 * u ^ 2) + l / 2 * exp (-2 * u ^ 2)) * exp (l ^ 2 / 2)

noncomputable def h (l x : ℝ) : ℝ := x * exp (-2 * x ^ 2) * exp (2 * l * x)

theorem h_eq (l x : ℝ) : h l x = k l (x - l / 2) := by
  unfold h k
  have : exp (-2 * x ^ 2) * exp (2 * l * x) = exp (-2 * (x - l / 2) ^ 2) * exp (l ^ 2 / 2) := by
    rw [← exp_add, ← exp_add]; ring_nf
  calc x * exp (-2 * x ^ 2) * exp (2 * l * x) = x * (exp (-2 * x ^ 2) * exp (2 * l * x)) := by ring
    _ = _ := by rw [this]; ring

theorem k_int (l : ℝ) : Integrable (k l) := by
  have h1 := integrable_mul_exp_neg_mul_sq (b := 2) (by norm_num)
  have h2 := integrable_exp_neg_mul_sq (b := 2) (by norm_num)
  exact ((h1.add (h2.const_mul (l / 2))).mul_const _)

theorem h_int (l : ℝ) : Integrable (h l) := by
  have : h l = fun x => k l (x - l / 2) := funext (h_eq l)
  rw [this]
  exact (k_int l).comp_sub_right _

theorem odd_zero : ∫ u : ℝ, u * exp (-2 * u ^ 2) = 0 := by
  have e : ∫ u : ℝ, (-u) * exp (-2 * (-u) ^ 2) = ∫ u : ℝ, u * exp (-2 * u ^ 2) :=
    integral_neg_eq_self (fun u : ℝ => u * exp (-2 * u ^ 2)) volume
  have e2 : ∫ u : ℝ, (-u) * exp (-2 * (-u) ^ 2) = -∫ u : ℝ, u * exp (-2 * u ^ 2) := by
    rw [← integral_neg]; congr 1; funext u; ring_nf
  linarith

theorem k_integral (l : ℝ) : ∫ u, k l u = l / 2 * √(π / 2) * exp (l ^ 2 / 2) := by
  have h1 := integrable_mul_exp_neg_mul_sq (b := 2) (by norm_num)
  have h2 := integrable_exp_neg_mul_sq (b := 2) (by norm_num)
  unfold k
  rw [integral_mul_const, integral_add h1 (h2.const_mul _), integral_const_mul, odd_zero,
    integral_gaussian]
  ring

theorem h_integral (l : ℝ) : ∫ x, h l x = l / 2 * √(π / 2) * exp (l ^ 2 / 2) := by
  rw [← k_integral l]
  simp_rw [h_eq l]
  exact integral_sub_right_eq_self (k l) (l / 2)

theorem f_eq (l x : ℝ) :
    f l x = 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) * ((h l x + h l (-x)) / 2) := by
  unfold f h
  rw [sinh_eq]
  have : exp (-(2 * l * x)) = exp (2 * l * -x) := by ring_nf
  rw [this]
  ring_nf

end OMA.P125500

open OMA.P125500 OMA.S_mo_125500 Real MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  have hI : Integrable (fun x => 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) *
      ((h l x + h l (-x)) / 2)) :=
    (((h_int l).add (h_int l).comp_neg).div_const 2).const_mul _
  have hfe : f l = fun x => 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) *
      ((h l x + h l (-x)) / 2) := funext (f_eq l)
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · unfold f
    have : 0 < sinh (2 * l * x) := sinh_pos_iff.2 (by positivity)
    positivity
  · rw [hfe]; exact hI.integrableOn
  · rw [hfe, integral_const_mul, integral_div,
      integral_add (h_int l).integrableOn ((h_int l).comp_neg).integrableOn,
      integral_comp_neg_Ioi (f := h l), neg_zero]
    have hs : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
    have hc := integral_add_compl hs (h_int l)
    rw [Set.compl_Ioi] at hc
    rw [hc, h_integral]
    have hpi : 0 < π := pi_pos
    have h2 : √(π / 2) = √π / √2 := by rw [sqrt_div hpi.le]
    rw [h2]
    have hsq : 0 < √π := sqrt_pos.2 hpi
    have hs2 : 0 < √2 := by positivity
    have he : exp (-(1 / 2) * l ^ 2) = (exp (l ^ 2 / 2))⁻¹ := by
      rw [← exp_neg]; ring_nf
    have hE : 0 < exp (l ^ 2 / 2) := exp_pos _
    rw [he]
    field_simp
    ring
