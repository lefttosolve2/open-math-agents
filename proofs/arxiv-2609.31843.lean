import OMAStatements.S_arxiv_2609_31843
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil => intro v; simp [OMA.S_arxiv_2609_31843.evolve]
  | cons p ps ih =>
    intro v
    rw [OMA.S_arxiv_2609_31843.evolve, ih]
    obtain ⟨a, i⟩ := p
    simp only [OMA.S_arxiv_2609_31843.applyInstruction, List.count_cons]
    push_cast
    cases i <;> simp [Prod.ext_iff] <;> split_ifs <;> omega
