import OMAStatements.S_mo_295205
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_295205.main := by
  intro n A B C D u v hu hv h1 h2
  refine ⟨vecMulVec u v, vecMulVec_ne_zero hu hv, rank_vecMulVec_le u v, ?_⟩
  rw [mul_vecMulVec, vecMulVec_mul, mul_vecMulVec, vecMulVec_mul, h1, h2, sub_self]
