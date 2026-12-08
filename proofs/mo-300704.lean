import OMAStatements.S_mo_300704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by simp, fun a b h => ?_⟩
  · grind
  · subst h
    simp
  · exact congrArg Prod.fst h
