import OMAStatements.S_mo_478650
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, hμ⟩
  let F : ℝ → ℝ := fun y => Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
  let G : ℝ → ℝ := fun y => Real.exp (-(1 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
  have h0 : ∫ y in Set.Ioi (0:ℝ), F y = μ := by
    have := hμ 0 le_rfl
    rw [show Real.exp (-(0:ℝ) ^ 2 / 2) = 1 by norm_num, mul_one] at this
    exact this
  have h1 : ∫ y in Set.Ioi (0:ℝ), G y = μ * Real.exp (-1 / 2) := by
    have := hμ 1 zero_le_one
    rw [show -(1:ℝ) ^ 2 / 2 = -1 / 2 by norm_num] at this
    exact this
  have eF : ∀ y, F y = Real.exp (-1 * y ^ 2) := fun y => by
    simp only [F]; rw [← Real.exp_add]; congr 1; ring
  have eG : ∀ y, G y = Real.exp (-1 / 2) * Real.exp (-1 * y ^ 2) * Real.exp (-y) := fun y => by
    simp only [G]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hFi : MeasureTheory.IntegrableOn F (Set.Ioi 0) := by
    have : F = fun y => Real.exp (-1 * y ^ 2) := funext eF
    rw [this]; exact (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hGc : Continuous G := by simp only [G]; fun_prop
  have hGi : MeasureTheory.IntegrableOn G (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.mono' hFi hGc.aestronglyMeasurable ?_
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
    have hy' : (0:ℝ) < y := hy
    rw [Real.norm_eq_abs, abs_of_pos (by rw [eG]; positivity), eG, eF]
    have a1 := Real.exp_le_one_iff.mpr (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
    have a2 := Real.exp_le_one_iff.mpr (show -y ≤ 0 by linarith)
    have p1 := Real.exp_pos (-1 * y ^ 2)
    have p3 := Real.exp_pos (-y)
    nlinarith [mul_le_mul a1 a2 p3.le zero_le_one]
  have hlt : ∀ y : ℝ, y ∈ Set.Ioi (0:ℝ) → G y < Real.exp (-1 / 2) * F y := by
    intro y hy
    have hy' : (0:ℝ) < y := hy
    rw [eG, eF]
    have := Real.exp_lt_exp.mpr (show -y < 0 by linarith)
    rw [Real.exp_zero] at this
    have p := mul_pos (Real.exp_pos (-1 / 2)) (Real.exp_pos (-1 * y ^ 2))
    nlinarith
  have hHi : MeasureTheory.IntegrableOn (fun y => Real.exp (-1 / 2) * F y - G y) (Set.Ioi 0) :=
    (hFi.const_mul _).sub hGi
  have hpos : 0 < ∫ y in Set.Ioi (0:ℝ), (Real.exp (-1 / 2) * F y - G y) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae _ hHi]
    · rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioi]
      have hsub : Set.Ioi (0:ℝ) ⊆
          Function.support (fun y => Real.exp (-1 / 2) * F y - G y) ∩ Set.Ioi 0 := by
        intro y hy
        refine ⟨?_, hy⟩
        rw [Function.mem_support]
        have := hlt y hy
        linarith
      calc (0 : ENNReal) < MeasureTheory.volume (Set.Ioi (0:ℝ)) := by simp
        _ ≤ _ := MeasureTheory.measure_mono hsub
    · exact (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun y hy => by
        have := hlt y hy
        simp only [Pi.zero_apply]
        linarith
  have hzero : ∫ y in Set.Ioi (0:ℝ), (Real.exp (-1 / 2) * F y - G y) = 0 := by
    rw [MeasureTheory.integral_sub (hFi.const_mul _) hGi, MeasureTheory.integral_const_mul, h0, h1]
    ring
  linarith
