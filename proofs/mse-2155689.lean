import OMAStatements.S_mse_2155689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2155689.main := by
  intro g β hg h0 h1 z hz
  have h := hg.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr hz.2) hz.1 (by ring : (1 - z) + z = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1] at h
  linarith
