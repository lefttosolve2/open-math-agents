import OMAStatements.S_mo_221131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221131.main := by
  intro S _ v w x y _ hxy
  rw [Prod.mk_le_mk, OrderDual.toDual_le_toDual]
  constructor
  · rintro ⟨h1, h2⟩ z ⟨hz1, hz2⟩
    exact ⟨h1.trans hz1, hz2.trans h2⟩
  · intro h
    exact ⟨(h ⟨le_rfl, hxy⟩).1, (h ⟨hxy, le_rfl⟩).2⟩
