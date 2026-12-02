import OMAStatements.S_mo_300704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have := congrArg Prod.fst h
      simp only at this
      rw [← this, neg_neg]
    · intro h
      subst h
      simp
  · simp
  · intro a b h
    exact congrArg Prod.fst h
