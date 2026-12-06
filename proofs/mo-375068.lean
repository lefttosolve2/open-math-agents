import OMAStatements.S_mo_375068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X X' _ _ hX hX'
  obtain ⟨e1⟩ := hX.2 X' _ hX'.1
  obtain ⟨e2⟩ := hX'.2 X _ hX.1
  exact ⟨e1.symm.trans ((Homeomorph.prodComm X X').trans e2)⟩
