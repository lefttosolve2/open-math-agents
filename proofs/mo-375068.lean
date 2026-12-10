import OMAStatements.S_mo_375068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X X2 _ _ h1 h2
  obtain ⟨e1⟩ := h1.2 X2 inferInstance h2.1
  obtain ⟨e2⟩ := h2.2 X inferInstance h1.1
  exact ⟨e1.symm.trans ((Homeomorph.prodComm X X2).trans e2)⟩
