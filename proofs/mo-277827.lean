import OMAStatements.S_mo_277827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  have h : ∀ x : ℝ, Real.exp (-t * (x ^ 2 + c)) = Real.exp (-t * c) * Real.exp (-t * x ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
