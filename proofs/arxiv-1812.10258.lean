import OMAStatements.S_arxiv_1812_10258

open OMA.S_arxiv_1812_10258 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' hc
  subst c
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [changeCoordinates]
  · rintro ⟨x,y⟩ ⟨z,w⟩; ext <;> simp [changeCoordinates,multiply] <;> ring
  · rintro ⟨x,y⟩; ext <;> simp [changeCoordinates,tensorChange,comultiply] <;> ring
  · rintro ⟨x,y⟩; simp [changeCoordinates,← mul_assoc]
  · rintro b ⟨x,y⟩; simp [changeCoordinates,mul_assoc]
