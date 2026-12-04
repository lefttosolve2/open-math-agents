import OMAStatements.S_arxiv_2609_31843
import Mathlib

open OMA.S_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil =>
    intro v
    simp [evolve]
  | cons p ps ih =>
    intro v
    rw [evolve, ih]
    obtain ⟨x, ins⟩ := p
    cases ins <;> simp [applyInstruction, List.count_cons] <;> split_ifs <;> omega