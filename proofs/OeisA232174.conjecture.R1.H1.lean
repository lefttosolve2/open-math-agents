import OMAReductions.R_OeisA232174_conjecture_R1

-- Step OeisA232174.conjecture.R1.H1: hypothesis H1 of reduction OeisA232174.conjecture.R1
-- Credit: @dogaozden



theorem OMA.solution : OMA.R_OeisA232174_conjecture_R1.H1 := by
  intro n hy0 hN
  unfold OeisA232174.A
  interval_cases n
  · exact ⟨1, 1, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 2, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 3, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 2, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 5, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 5, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 3, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 8, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 7, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 6, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 7, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 12, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨9, 5, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 13, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 13, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨11, 6, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 13, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨13, 6, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨11, 9, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨8, 13, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 19, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 20, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 19, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 24, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 23, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 25, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨13, 15, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 24, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨13, 17, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 26, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨23, 9, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨14, 19, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 29, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨8, 27, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨11, 25, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 35, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨33, 5, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨11, 28, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨7, 33, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 36, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨13, 29, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨9, 34, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 39, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨14, 31, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨13, 33, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨6, 41, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨23, 25, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 44, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨21, 29, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 46, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨31, 21, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨14, 39, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨35, 19, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨8, 47, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 51, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 52, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 57, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 54, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨13, 47, (by norm_num), (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
