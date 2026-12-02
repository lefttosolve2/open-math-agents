import OMAStatements.S_mo_484024

theorem OMA.solution : type_of% @OMA.S_mo_484024.main := by
  intro ε hε
  exact ⟨cornersTheoremBound (ε / 3), fun n hn A hA hAε => roth_3ap_theorem_nat ε hε hn A hA hAε⟩
