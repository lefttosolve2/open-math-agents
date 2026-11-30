import OMAReductions.R_OeisA69922_conjecture_R1

theorem OMA.k (n m : ℕ) (h1 : n ^ n ≤ m) (h2 : m ≤ n ^ n + n ^ 2) (hp : m.Prime) :
    1 ≤ OeisA69922.a n := by
  unfold OeisA69922.a
  apply Finset.card_pos.2
  exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hp⟩⟩

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA69922_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · apply OMA.k 1 2 <;> norm_num
  · apply OMA.k 2 5 <;> norm_num
  · apply OMA.k 3 29 <;> norm_num
  · apply OMA.k 4 257 <;> norm_num
  · apply OMA.k 5 3137 <;> norm_num
  · apply OMA.k 6 46663 <;> norm_num
  · apply OMA.k 7 823547 <;> norm_num
  · apply OMA.k 8 16777259 <;> norm_num
  · apply OMA.k 9 387420499 <;> norm_num
