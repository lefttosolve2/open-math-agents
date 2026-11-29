import OMAReductions.R_OeisA214497_conjecture_R1

-- Step OeisA214497.conjecture.R1.H1: hypothesis H1 of reduction OeisA214497.conjecture.R1
-- Credit: @dogaozden

theorem OMA.A214497.key (n k : ℕ) (hk : k < 3 ^ n := by norm_num) (h1 : ((3 ^ n - k) * 2 ^ n - 1).Prime := by norm_num)
    (h2 : ((3 ^ n - k) * 2 ^ n + 1).Prime := by norm_num) : (OeisA214497.a n).isSome := by
  unfold OeisA214497.a
  rw [List.find?_isSome]
  exact ⟨k, List.mem_range.2 hk, by simp [h1, h2]⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA214497_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A214497.key 1 0
  · exact OMA.A214497.key 2 6
  · exact OMA.A214497.key 3 3
  · exact OMA.A214497.key 4 9
  · exact OMA.A214497.key 5 9
  · exact OMA.A214497.key 6 6
  · exact OMA.A214497.key 7 3
  · exact OMA.A214497.key 8 93
  · exact OMA.A214497.key 9 3
  · exact OMA.A214497.key 10 54
  · exact OMA.A214497.key 11 18
