import OMAStatements.S_mo_300704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, ?_⟩
  · constructor
    · intro h
      have h1 : -y = x := congrArg Prod.fst h
      rw [← h1, neg_neg]
    · intro h
      rw [h]
      simp
  · intro a b h
    exact congrArg Prod.fst h
