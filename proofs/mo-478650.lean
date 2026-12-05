import OMAStatements.S_mo_478650
import Mathlib

namespace OMA.P_mo_478650

open OMA.S_mo_478650
open MeasureTheory Set

theorem disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, hμ⟩
  have h0 := hμ 0 le_rfl
  have h10 := hμ 10 (by norm_num)
  have hsimp0 : ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) = μ := by
    have hf : (fun y : ℝ => Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) =
        fun y : ℝ => Real.exp (-y ^ 2) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [hf] at h0
    simpa using h0
  have hsimp10 : ∫ y in Ioi (0 : ℝ), Real.exp (-10 * y - y ^ 2) = μ := by
    have hf : (fun y : ℝ => Real.exp (-(10 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) =
        fun y : ℝ => Real.exp (-(10 : ℝ) ^ 2 / 2) * Real.exp (-10 * y - y ^ 2) := by
      ext y; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hf, integral_const_mul] at h10
    have hpos : Real.exp (-(10 : ℝ) ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    exact mul_left_cancel₀ hpos (by simpa [mul_comm] using h10)
  have hge : Real.exp (-1) ≤ μ := by
    rw [← hsimp0]
    have hint : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2)) (Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun y : ℝ => Real.exp (-(1 : ℝ) * y)) (Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0
      refine (hdom.const_mul (Real.exp 1)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (y - 1)]
    have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun y hy => hy.1
    have h1 : ∫ y in Ioc (0 : ℝ) 1, Real.exp (-1) ≤
        ∫ y in Ioc (0 : ℝ) 1, Real.exp (-y ^ 2) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hint.mono_set hsub) measurableSet_Ioc fun y hy => ?_
      apply Real.exp_le_exp.mpr
      nlinarith [hy.1, hy.2]
    have h2 : ∫ y in Ioc (0 : ℝ) 1, Real.exp (-y ^ 2) ≤
        ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun y hy => hsub hy)
    have hc : ∫ y in Ioc (0 : ℝ) 1, Real.exp (-1) = Real.exp (-1) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    linarith
  have hle : μ ≤ 1 / 10 := by
    rw [← hsimp10]
    have hdom : IntegrableOn (fun y : ℝ => Real.exp (-10 * y)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num : -(10 : ℝ) < 0) 0
    have hint : IntegrableOn (fun y : ℝ => Real.exp (-10 * y - y ^ 2)) (Ioi (0 : ℝ)) := by
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg y]
    have hmono : ∫ y in Ioi (0 : ℝ), Real.exp (-10 * y - y ^ 2) ≤
        ∫ y in Ioi (0 : ℝ), Real.exp (-10 * y) := by
      refine setIntegral_mono_on hint hdom measurableSet_Ioi fun y _ => ?_
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg y]
    have heval : ∫ y in Ioi (0 : ℝ), Real.exp (-10 * y) = 1 / 10 := by
      rw [integral_exp_mul_Ioi (by norm_num : -(10 : ℝ) < 0) 0]
      norm_num
    linarith
  have hexp : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  linarith

end OMA.P_mo_478650

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) :=
  OMA.P_mo_478650.disproof
