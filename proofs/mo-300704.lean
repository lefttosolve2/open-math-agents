import OMAStatements.S_mo_300704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, fun a b h => (Prod.mk.inj h).1⟩
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, -⟩
    rw [← h1, neg_neg]
  · rintro rfl
    simp
