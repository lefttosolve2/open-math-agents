import OMAStatements.S_mo_300704
import Mathlib

open OMA.S_mo_300704


theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨⟨fun h => (Prod.mk.inj h).2.symm, fun h => by subst h; simp⟩, by simp,
    fun a b h => (Prod.mk.inj h).1⟩
