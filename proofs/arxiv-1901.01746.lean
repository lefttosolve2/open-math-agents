import OMAStatements.S_arxiv_1901_01746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01746.main := by
  intro F _ V _ _ q x y h
  apply CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
  rw [QuadraticMap.isOrtho_def]
  unfold QuadraticMap.polar at h
  linear_combination h
