import OMAStatements.S_arxiv_2609_31843
import Mathlib

open OMA.S_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps v
  induction steps generalizing σ with
  | nil => simp [evolve]
  | cons p ps ih =>
    rcases p with ⟨x, i⟩
    rw [evolve, ih]
    cases i <;> simp [applyInstruction, List.count_cons, beq_iff_eq] <;>
      split_ifs <;> omega
