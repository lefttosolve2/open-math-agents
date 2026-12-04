import OMAStatements.S_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps v
  induction steps generalizing σ with
  | nil => simp [OMA.S_arxiv_2609_31843.evolve]
  | cons p ps ih =>
      rcases p with ⟨x, instruction⟩
      have hright : x = v - 1 ↔ v = x + 1 := by omega
      have hleft : x = v + 1 ↔ v = x - 1 := by omega
      have hsite : x = v ↔ v = x := eq_comm
      rw [OMA.S_arxiv_2609_31843.evolve, ih]
      cases instruction <;>
        simp [OMA.S_arxiv_2609_31843.applyInstruction, List.count_cons, hright, hleft, hsite] <;>
        (try split_ifs) <;> omega
