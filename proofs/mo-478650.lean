import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set Real

/-- The ratio `∫_{y>0} e^{-(x+y)²/2} e^{-y²/2} dy / e^{-x²/2} = ∫_{y>0} e^{-xy-y²} dy` is
strictly smaller at `x = 1` than at `x = 0`, so it is not a constant `μ`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, h⟩
  have h0 := h 0 le_rfl
  have h1 := h 1 zero_le_one
  have e0 : (fun y : ℝ => exp (-(0 + y) ^ 2 / 2) * exp (-y ^ 2 / 2)) = fun y => exp (-1 * y ^ 2) := by
    funext y; rw [← exp_add]; congr 1; ring
  have e1 : (fun y : ℝ => exp (-(1 + y) ^ 2 / 2) * exp (-y ^ 2 / 2)) =
      fun y => exp (-1 / 2) * exp (-y - y ^ 2) := by
    funext y; rw [← exp_add, ← exp_add]; congr 1; ring
  have hx0 : exp (-(0 : ℝ) ^ 2 / 2) = 1 := by norm_num
  have hx1 : exp (-(1 : ℝ) ^ 2 / 2) = exp (-1 / 2) := by norm_num
  rw [e0, hx0, mul_one] at h0
  rw [e1, integral_const_mul, hx1] at h1
  have hc : (0 : ℝ) < exp (-1 / 2) := exp_pos _
  have heq : ∫ y in Ioi (0 : ℝ), exp (-y - y ^ 2) = ∫ y in Ioi (0 : ℝ), exp (-1 * y ^ 2) := by
    apply mul_left_cancel₀ hc.ne'
    rw [h1, h0, mul_comm]
  have hg : IntegrableOn (fun y : ℝ => exp (-1 * y ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hf : IntegrableOn (fun y : ℝ => exp (-y - y ^ 2)) (Ioi 0) := by
    refine hg.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    have : (0 : ℝ) < y := hy
    nlinarith
  have hpos : 0 < ∫ y in Ioi (0 : ℝ), (exp (-1 * y ^ 2) - exp (-y - y ^ 2)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsup : Function.support (fun y : ℝ => exp (-1 * y ^ 2) - exp (-y - y ^ 2)) ∩ Ioi 0 =
          Ioi 0 := by
        ext y
        simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
        intro hy
        have : exp (-y - y ^ 2) < exp (-1 * y ^ 2) := exp_lt_exp.mpr (by nlinarith)
        linarith
      rw [hsup, Real.volume_Ioi]
      simp
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      have : (0 : ℝ) < y := hy
      have : exp (-y - y ^ 2) ≤ exp (-1 * y ^ 2) := exp_le_exp.mpr (by nlinarith)
      simp only [Pi.zero_apply]
      linarith
    · exact hg.sub hf
  rw [integral_sub hg hf, heq, sub_self] at hpos
  exact lt_irrefl _ hpos
