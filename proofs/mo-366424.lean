import OMAStatements.S_mo_366424
import Mathlib

open OMA.S_mo_366424

theorem OMA.solution : type_of% @OMA.S_mo_366424.main := by
  intro n d k p
  refine ⟨fun i => if i.val < k then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp
    split_ifs <;> norm_num
  · intro j
    simp [Finset.sum_filter]