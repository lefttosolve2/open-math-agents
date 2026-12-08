import OMAReductions.R_oeis_a284343_R1

theorem OMA.solution : OMA.R_oeis_a284343_R1.H1 := by
  intro c hc n hn
  rcases hc with rfl | rfl | rfl
  · interval_cases n
    · exact ⟨0, 0, 0, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 1, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 2, 2, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 2, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 3, 0, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 3, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 0, 0, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 3, 3, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 2, 2, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 4, 0, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨4, 2, 2, 2, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 0, 3, 4, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 5, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 4, 3, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 0, 0, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 3, 5, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨4, 2, 2, 4, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 6, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 3, 3, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 4, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨4, 0, 0, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 4, 6, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 7, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨2, 0, 4, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 4, 5, 4, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 5, 5, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 0, 6, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 4, 6, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 2, 3, 7, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 0, 0, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 6, 4, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 8, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 3, 5, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 6, 5, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 5, 5, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 3, 8, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 2, 3, 8, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 5, 7, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 6, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 9, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 6, 6, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 4, 8, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 4, 5, 7, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 1, 3, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 6, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 3, 9, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 2, 3, 9, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 7, 7, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 6, 8, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 3, 9, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨4, 6, 6, 4, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 10, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 7, 7, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 4, 8, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 6, 8, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨4, 4, 4, 8, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 7, 8, 1, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨1, 3, 5, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 4, 6, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 5, 9, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 4, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 6, 7, 6, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 5, 7, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 6, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 2, 11, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 8, 8, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 7, 8, 4, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 5, 5, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 5, 10, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 7, 7, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 3, 11, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 6, 6, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 8, 8, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 5, 10, 2, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 3, 3, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 7, 9, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 4, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 5, 6, 9, by norm_num, by norm_num, Or.inr ⟨0, by norm_num⟩⟩
    · exact ⟨0, 0, 0, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 0, 6, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 7, 7, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 4, 8, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · interval_cases n
    · exact ⟨0, 0, 0, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 1, 1, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 2, 2, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 1, 2, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 0, 3, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 3, 1, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 2, 2, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 3, 2, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 2, 4, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 0, 0, 5, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 1, 5, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 0, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 1, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 3, 3, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 4, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 4, 4, 4, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 4, 6, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 1, 7, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 0, 4, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 3, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 5, 5, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 2, 7, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 4, 6, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 7, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 2, 4, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨4, 3, 7, 0, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 5, 5, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 6, 6, 1, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 4, 6, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 5, 7, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 6, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 1, 9, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 6, 6, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 5, 5, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 5, 7, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 2, 9, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 1, 5, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 1, 7, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 7, 7, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 6, 8, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 3, 9, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 0, 0, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 1, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 7, 7, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 4, 8, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 6, 8, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 2, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 3, 9, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 4, 6, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 5, 9, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 4, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 3, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 5, 7, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 0, 11, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 1, 11, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 8, 8, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 5, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 2, 11, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 7, 7, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 8, 8, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 7, 7, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 3, 3, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 7, 9, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 4, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 3, 11, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 0, 0, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 0, 6, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 7, 7, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 0, 0, 12, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  · interval_cases n
    · exact ⟨0, 0, 0, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 0, 2, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 1, 2, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 2, 2, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 0, 3, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 2, 2, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 3, 2, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 2, 2, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 0, 5, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 1, 5, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 0, 4, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 5, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 3, 4, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 0, 0, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 0, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 1, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 2, 4, 4, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 4, 4, 3, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 3, 3, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 2, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 2, 4, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 1, 7, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 4, 6, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 3, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 0, 4, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 2, 7, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 5, 5, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 0, 4, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 4, 6, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 3, 7, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 0, 0, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 0, 8, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 1, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 6, 6, 1, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 5, 5, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 6, 6, 2, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 4, 6, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 5, 7, 2, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 6, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 1, 1, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 1, 9, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 2, 4, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 5, 5, 6, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 6, 6, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 2, 9, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 5, 7, 4, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 2, 6, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 5, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 1, 3, 9, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 5, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 7, 7, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 0, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 1, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 6, 8, 0, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨3, 0, 4, 9, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 7, 7, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 2, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 6, 8, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 3, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨8, 4, 4, 4, by norm_num, by norm_num, Or.inr ⟨2, by norm_num⟩⟩
    · exact ⟨0, 4, 4, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 5, 5, 8, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 3, 5, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 4, 6, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 3, 3, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 3, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 0, 4, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 0, 11, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 1, 1, 11, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 2, 6, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 2, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 5, 7, 7, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 8, 8, 0, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 2, 2, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 2, 11, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 5, 5, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 4, 4, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 4, 4, 10, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 7, 7, 6, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 5, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 6, 6, 8, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 8, 8, 3, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 8, 8, 3, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 3, 3, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 3, 3, 11, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨2, 0, 4, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 2, 4, 11, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨2, 3, 7, 9, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 0, 0, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 0, 0, 12, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨0, 1, 1, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 7, 7, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨1, 7, 7, 7, by norm_num, by norm_num, Or.inr ⟨1, by norm_num⟩⟩
    · exact ⟨1, 0, 2, 12, by norm_num, by norm_num, Or.inl (by norm_num)⟩
    · exact ⟨0, 5, 5, 10, by norm_num, by norm_num, Or.inl (by norm_num)⟩
