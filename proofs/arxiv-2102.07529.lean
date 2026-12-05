import OMAStatements.S_arxiv_2102_07529

open OMA.S_arxiv_2102_07529 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529.main := by
  intro a b m₁ m₂ m₃ m₄ u v w z
  cases a <;> cases b <;> cases m₁ <;> cases m₂ <;> cases m₃ <;> cases m₄ <;>
    simp [surgery,signAdjustment] <;> intros <;> first | decide | omega
