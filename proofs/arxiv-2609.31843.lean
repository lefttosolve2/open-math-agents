import OMAStatements.S_arxiv_2609_31843

open OMA.S_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil => intro v; simp [evolve]
  | cons p ps ih =>
      intro v
      rw [evolve, ih]
      clear ih
      rcases p with ⟨x, d⟩
      cases d <;> simp [applyInstruction, List.count_cons]
      all_goals split_ifs <;> (try simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]) <;> omega