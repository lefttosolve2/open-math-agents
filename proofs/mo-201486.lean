import OMAStatements.S_mo_201486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201486.main := by
  refine ⟨fun x y h => ?_, Real.sqrt (1 / 2), Real.sqrt (1 / 2), ?_⟩
  · rcases le_total (x ^ 2) (y ^ 2) with hl | hl
    · rw [min_eq_left hl]; nlinarith
    · rw [min_eq_right hl]; nlinarith
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
