import OMAStatements.S_mse_1286465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1286465.main := by
  intro x h
  have e1 : Real.cos (5 * x) = Real.cos (3 * x) * Real.cos (2 * x) - Real.sin (3 * x) * Real.sin (2 * x) := by
    rw [← Real.cos_add]
    ring_nf
  have e2 : Real.cos (4 * x) = Real.cos (3 * x) * Real.cos x - Real.sin (3 * x) * Real.sin x := by
    rw [← Real.cos_add]
    ring_nf
  have e3 : Real.cos (2 * x) = Real.cos (3 * x) * Real.cos x + Real.sin (3 * x) * Real.sin x := by
    rw [← Real.cos_sub]
    ring_nf
  have e4 : Real.cos x = Real.cos (3 * x) * Real.cos (2 * x) + Real.sin (3 * x) * Real.sin (2 * x) := by
    rw [← Real.cos_sub]
    ring_nf
  rw [div_eq_iff h]
  linear_combination e1 + e2 + e3 + e4
