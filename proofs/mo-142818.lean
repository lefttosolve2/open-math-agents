import OMAStatements.S_mo_142818
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_142818.main := by
  refine ⟨5, 6, by norm_num, by norm_num, ?_⟩
  rintro x ⟨hx1, hx2⟩ ⟨s, hs0, hse⟩
  have hneg : x ^ 3 - 112 * x + 400 < 0 := by
    nlinarith [sq_nonneg (x-5), sq_nonneg (x-6), mul_pos (sub_pos.2 hx1) (sub_pos.2 hx2)]
  nlinarith [sq_nonneg s]
