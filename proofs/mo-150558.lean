import OMAStatements.S_mo_150558
import Mathlib.Tactic.Positivity

open MeasureTheory Real Set OMA.S_mo_150558

theorem OMA.solution : type_of% @OMA.S_mo_150558.main := by
  intro b x hb hx g
  let f (z : ℝ) := (√(π/b))⁻¹ * exp (-b*z^2)
  have hf : Integrable f := (integrable_exp_neg_mul_sq hb).const_mul _
  have hg : Integrable g := hf.comp_sub_left x
  have hn : Integrable (fun y => g (-y)) := hg.comp_neg
  have total : (∫ y, g y) = 1 := by
    change (∫ y, f (x-y)) = 1
    rw [integral_sub_left_eq_self f volume x]
    unfold f
    rw [integral_const_mul,integral_gaussian,inv_mul_cancel₀ (by positivity)]
  have sum : (∫ y in Iic 0, g y) + (∫ y in Ioi 0, g y) = 1 :=
    (intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn).trans total
  have flip : (∫ y in Ioi 0, g (-y)) = ∫ y in Iic 0, g y := by
    simpa using integral_comp_neg_Ioi 0 g
  have pos (y) : 0 < g y := by unfold g gauss; positivity
  have loss : 0 < ∫ y in Iic 0, g y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall
      (fun y => (pos y).le)) hg.integrableOn]
    have h : Function.support g = univ := Set.eq_univ_of_forall (fun y => (pos y).ne')
    simp [h]
  refine ⟨by simp,?_,?_,?_,?_⟩
  · intro y hy
    apply sub_pos.mpr
    unfold g gauss
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [Real.exp_lt_exp]
    apply mul_lt_mul_of_neg_left _ (by linarith : -b < 0)
    nlinarith
  · rw [integral_add hg.integrableOn hn.integrableOn,flip,add_comm]
    exact sum
  · rw [integral_sub hg.integrableOn hn.integrableOn,flip]
    linarith
  · rw [integral_sub hg.integrableOn hn.integrableOn,flip]
    linarith
