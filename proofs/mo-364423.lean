import OMAStatements.S_mo_364423
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A h x y
  rw [dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]
