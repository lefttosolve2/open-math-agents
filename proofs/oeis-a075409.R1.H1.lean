import OMAReductions.R_oeis_a075409_R1

-- Step oeis-a075409.R1.H1: hypothesis H1 of reduction oeis-a075409.R1
-- Credit: @58trgrgy2s-oss
-- For 2 ≤ n ≤ 8, explicit witnesses m = 0, 1, 5, 7, 19, 19, 31 with n! ± m prime (norm_num).

theorem OMA.solution : OMA.R_oeis_a075409_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, by decide, by decide, by decide⟩
  · exact ⟨1, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨5, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨7, by decide, by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨19, by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨19, by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
  · exact ⟨31, by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
