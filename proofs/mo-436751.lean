import OMAStatements.S_mo_436751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436751.main := by
  intro α β f g hf hg
  obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein hf hg
  exact ⟨h, hh⟩
