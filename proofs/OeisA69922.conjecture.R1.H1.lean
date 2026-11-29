import OMAReductions.R_OeisA69922_conjecture_R1

-- Step OeisA69922.conjecture.R1.H1: hypothesis H1 of reduction OeisA69922.conjecture.R1
-- Credit: @dogaozden

theorem OMA.A69922.key (n m : ℕ) (h1 : n ^ n ≤ m := by norm_num) (h2 : m ≤ n ^ n + n ^ 2 := by norm_num) (hp : m.Prime := by norm_num) :
    1 ≤ OeisA69922.a n := by
  unfold OeisA69922.a
  apply Finset.card_pos.2
  exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hp⟩⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA69922_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A69922.key 1 2
  · exact OMA.A69922.key 2 5
  · exact OMA.A69922.key 3 29
  · exact OMA.A69922.key 4 257
  · exact OMA.A69922.key 5 3137
  · exact OMA.A69922.key 6 46663
  · exact OMA.A69922.key 7 823547
  · exact OMA.A69922.key 8 16777259
  · exact OMA.A69922.key 9 387420499
