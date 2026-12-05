import OMAStatements.S_mo_84019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := by
  intro x hx y
  have hs : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  constructor
  · rintro rfl
    have hpos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos]
    field_simp
    nlinarith [hsq]
  · rintro ⟨hy, rfl⟩
    have h1 : Real.cosh y ^ 2 - 1 = Real.sinh y ^ 2 := by rw [Real.cosh_sq]; ring
    rw [h1, Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hy), Real.cosh_add_sinh, Real.log_exp]
