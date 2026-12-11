import OMAStatements.S_mse_587392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_587392.main := by
  intro x hx0 hx1
  have hpi := Real.pi_pos
  rcases le_total x (1 / 2) with h | h
  · have a1 : 0 ≤ Real.pi * x := by positivity
    have a2 : Real.pi * x ≤ Real.pi / 2 := by nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
    have := Real.mul_le_sin a1 a2
    have e : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      first | (field_simp; ring) | field_simp
    linarith
  · have hs : Real.sin (Real.pi * x) = Real.sin (Real.pi - Real.pi * x) := (Real.sin_pi_sub _).symm
    rw [hs]
    have a1 : 0 ≤ Real.pi - Real.pi * x := by nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ 1 - x)]
    have a2 : Real.pi - Real.pi * x ≤ Real.pi / 2 := by nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ x - 1 / 2)]
    have := Real.mul_le_sin a1 a2
    have e : 2 / Real.pi * (Real.pi - Real.pi * x) = 2 * (1 - x) := by
      first | (field_simp; ring) | field_simp
    linarith
