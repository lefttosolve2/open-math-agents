import OMAStatements.S_mo_300704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, fun a b h => congrArg Prod.fst h⟩
  rw [Prod.mk.injEq]
  constructor
  · intro h
    exact h.2.symm
  · intro h
    rw [h]
    simp
