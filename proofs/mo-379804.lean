import OMAStatements.S_mo_379804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379804.main := by
  intro α A B C
  unfold OMA.S_mo_379804.unionStar
  refine ⟨fun X => ?_, ?_, ?_, Set.image2_union_right, Set.image2_empty_right, Set.image2_empty_left⟩
  · grind
  · grind
  · aesop
