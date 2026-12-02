import OMAStatements.S_mo_300704
import Mathlib

open OMA.S_mo_300704 in
theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, fun a b h => (Prod.mk.inj h).1⟩
  constructor
  · intro h
    have := (Prod.mk.inj h).1
    rw [← this, neg_neg]
  · intro h
    subst h
    simp
