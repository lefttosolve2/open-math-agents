import OMAStatements.S_mo_239529
import Mathlib

open OMA.S_mo_239529


theorem OMA.solution : type_of% @OMA.S_mo_239529.main := by
  refine ⟨fun t => by simp only [f]; nlinarith [sq_nonneg (t - 1/2)], by simp only [f]; norm_num,
    fun t s w hw hw1 => ?_⟩
  simp only [f]
  nlinarith [mul_nonneg (mul_nonneg hw (sub_nonneg.2 hw1)) (sq_nonneg (t - s))]
