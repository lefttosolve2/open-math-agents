import OMAReductions.R_OeisA196697_conjecture_1_R1

-- Step OeisA196697.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA196697.conjecture_1.R1
-- Credit: @dogaozden

theorem OMA.A196697.key (n k m : ℕ) (hk : k < n := by norm_num)
    (hm : m = 2 ^ n + 2 ^ k + 1 ∨ m = 2 ^ n + 2 ^ k - 1 ∨ m = 2 ^ n - 2 ^ k + 1 ∨ m = 2 ^ n - 2 ^ k - 1 := by norm_num)
    (hp : m.Prime := by norm_num) : 0 < OeisA196697.a n := by
  unfold OeisA196697.a
  dsimp only
  apply Finset.card_pos.2
  refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, ?_⟩, hp⟩⟩
  rcases hm with h | h | h | h <;> simp [h]

theorem OMA.solution : OMA.R_OeisA196697_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A196697.key 1 0 2
  · exact OMA.A196697.key 2 0 2
  · exact OMA.A196697.key 3 1 11
  · exact OMA.A196697.key 4 1 19
  · exact OMA.A196697.key 5 1 31
  · exact OMA.A196697.key 6 1 67
  · exact OMA.A196697.key 7 1 131
  · exact OMA.A196697.key 8 1 257
  · exact OMA.A196697.key 9 1 509
  · exact OMA.A196697.key 10 1 1021
  · exact OMA.A196697.key 11 2 2053
  · exact OMA.A196697.key 12 1 4099
  · exact OMA.A196697.key 13 1 8191
  · exact OMA.A196697.key 14 1 16381
  · exact OMA.A196697.key 15 1 32771
  · exact OMA.A196697.key 16 1 65539
  · exact OMA.A196697.key 17 1 131071
  · exact OMA.A196697.key 18 1 262147
  · exact OMA.A196697.key 19 1 524287
  · exact OMA.A196697.key 20 1 1048573
  · exact OMA.A196697.key 21 3 2097143
  · exact OMA.A196697.key 22 1 4194301
