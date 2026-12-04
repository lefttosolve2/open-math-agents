import OMAStatements.S_mo_300704
import Mathlib

-- Elementary facts about negation in an additive group.

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have h1 : -y = x := (Prod.mk.inj h).1
    rw [← h1, neg_neg]
  · rintro rfl
    rw [neg_neg]
  · rw [neg_neg, neg_neg]
  · intro a b h
    exact (Prod.mk.inj h).1
