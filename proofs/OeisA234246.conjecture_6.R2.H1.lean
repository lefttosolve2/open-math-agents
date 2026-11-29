import OMAReductions.R_OeisA234246_conjecture_6_R2

/-! Finite verification for OeisA234246.conjecture_6 (range 8..100). -/

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R2.H1 := by
  intro n hn7 hn10 hn19 hn100
  interval_cases n
  · exact ⟨3, by norm_num, by norm_num, 2, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 2, by decide⟩
  · exact absurd rfl hn10
  · exact ⟨3, by norm_num, by norm_num, 2, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 2, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 2, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 2, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 2, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 2, by decide⟩
  · exact absurd rfl hn19
  · exact ⟨5, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨5, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨8, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨9, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨5, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨10, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨5, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨11, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨5, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨8, by norm_num, by norm_num, 3, by decide⟩
  · exact ⟨5, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨8, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨13, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨7, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨8, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨14, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨10, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨13, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨7, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨5, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨9, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨11, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨8, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨7, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨5, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨9, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨13, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨8, by norm_num, by norm_num, 4, by decide⟩
  · exact ⟨22, by norm_num, by norm_num, 7, by decide⟩
  · exact ⟨7, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨14, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨9, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨22, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 8, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 8, by decide⟩
  · exact ⟨9, by norm_num, by norm_num, 8, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 8, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨15, by norm_num, by norm_num, 7, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨13, by norm_num, by norm_num, 7, by decide⟩
  · exact ⟨7, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 7, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 7, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨19, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨13, by norm_num, by norm_num, 8, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨3, by norm_num, by norm_num, 9, by decide⟩
  · exact ⟨4, by norm_num, by norm_num, 9, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 6, by decide⟩
  · exact ⟨6, by norm_num, by norm_num, 9, by decide⟩
  · exact ⟨18, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨7, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨14, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨9, by norm_num, by norm_num, 5, by decide⟩
  · exact ⟨15, by norm_num, by norm_num, 8, by decide⟩
