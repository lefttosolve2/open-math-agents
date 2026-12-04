import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, h⟩
  have h0 := h 0 le_rfl
  have h1 := h 1 zero_le_one
  -- integrability of the two relevant integrands on (0, ∞)
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2)) (Ioi 0) := by
    have := integrable_exp_neg_mul_sq (b := 1) one_pos
    simpa using this.integrableOn (s := Ioi (0 : ℝ))
  have hint2 : IntegrableOn (fun y : ℝ => Real.exp (-y) * Real.exp (-y ^ 2)) (Ioi 0) := by
    refine Integrable.mono' hint ?_ ?_
    · exact (by fun_prop : Continuous fun y : ℝ =>
        Real.exp (-y) * Real.exp (-y ^ 2)).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
      have hy' : (0 : ℝ) < y := hy
      have hpos : 0 < Real.exp (-y) * Real.exp (-y ^ 2) := by positivity
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      have h3 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
      nlinarith
  -- x = 0 gives μ = ∫ exp(-y^2)
  have e0 : μ = ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) := by
    have hpt : ∀ y : ℝ, Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
        = Real.exp (-y ^ 2) := by
      intro y
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [hpt] at h0
    simpa using h0.symm
  -- x = 1 gives ∫ exp(-y) exp(-y^2) = μ
  have e1 : (∫ y in Ioi (0 : ℝ), Real.exp (-y) * Real.exp (-y ^ 2)) = μ := by
    have hpt : ∀ y : ℝ, Real.exp (-(1 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
        = Real.exp (-1 ^ 2 / 2) * (Real.exp (-y) * Real.exp (-y ^ 2)) := by
      intro y
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp only [hpt] at h1
    rw [integral_const_mul] at h1
    have hne : Real.exp (-1 ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    exact mul_left_cancel₀ hne (h1.trans (mul_comm _ _))
  have key : ∫ y in Ioi (0 : ℝ),
      (Real.exp (-y ^ 2) - Real.exp (-y) * Real.exp (-y ^ 2)) = 0 := by
    rw [integral_sub hint hint2, e1, ← e0, sub_self]
  have pos : 0 < ∫ y in Ioi (0 : ℝ),
      (Real.exp (-y ^ 2) - Real.exp (-y) * Real.exp (-y ^ 2)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun y : ℝ =>
          Real.exp (-y ^ 2) - Real.exp (-y) * Real.exp (-y ^ 2)) ∩ Ioi 0 = Ioi 0 := by
        apply inter_eq_right.mpr
        intro y hy
        have hy' : (0 : ℝ) < y := hy
        rw [Function.mem_support]
        have h3 : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have h4 : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
        nlinarith
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
      have hy' : (0 : ℝ) < y := hy
      have h3 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
      show (0 : ℝ) ≤ Real.exp (-y ^ 2) - Real.exp (-y) * Real.exp (-y ^ 2)
      nlinarith
    · exact hint.sub hint2
  linarith
