import OMAStatements.S_mo_277827
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  calc ∫ x : ℝ, Real.exp (-t * (x ^ 2 + c))
      = ∫ x : ℝ, Real.exp (-t * x ^ 2) * Real.exp (-t * c) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [← Real.exp_add]
          congr 1
          ring
    _ = Real.exp (-t * c) * ∫ x : ℝ, Real.exp (-t * x ^ 2) := by
          rw [integral_mul_const, mul_comm]
    _ = Real.exp (-t * c) * Real.sqrt (Real.pi / t) := by
          rw [integral_gaussian]
