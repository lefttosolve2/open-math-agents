import OMAStatements.S_arxiv_2609_31843

open OMA.S_arxiv_2609_31843 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil => intro v; simp [evolve]
  | cons p ps ih =>
    intro v
    simp only [evolve]
    rw [ih]
    obtain ⟨x, ins⟩ := p
    simp only [List.count_cons, applyInstruction]
    cases ins <;> simp <;> split_ifs <;> omega
