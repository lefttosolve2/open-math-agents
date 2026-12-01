import OMAStatements.S_mo_429122
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429122.main := by
  intro f hf hpos
  exact ⟨(strictMono_of_deriv_pos hpos).injective, hf⟩