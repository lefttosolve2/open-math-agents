import OMAReductions.R_oeis_a020744_R1_H2_R1

-- Step oeis-a020744.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a020744.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ m : ℕ, 5 < m → m ≤ 155 → Odd m → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ m = p + q + r

theorem OMA.solution : OMA.R_oeis_a020744_R1_H2_R1.H1 := by
  intro m h1 h2 h3
  interval_cases m
  · exact absurd h3 (by decide)
  · exact ⟨3, 2, 2, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 3, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 5, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 7, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 11, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 13, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 13, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 17, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 19, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 19, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 23, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 23, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 23, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 29, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 31, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 31, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 37, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 37, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 41, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 43, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 43, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 47, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 47, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 47, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 53, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 53, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 53, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 59, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 61, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 61, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 61, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 67, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 67, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 71, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 73, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 73, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 73, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 79, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 79, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 83, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 83, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 83, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 89, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 89, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 89, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 19, 79, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 97, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 97, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 101, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 103, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 103, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 107, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 109, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 109, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 113, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 113, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 113, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 13, 109, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 11, 113, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 13, 113, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 19, 109, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 127, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 127, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 131, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 131, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 131, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 137, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 139, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 5, 139, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 7, 139, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 11, 137, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 11, 139, by norm_num, by norm_num, by norm_num, rfl⟩
  · exact absurd h3 (by decide)
  · exact ⟨3, 3, 149, by norm_num, by norm_num, by norm_num, rfl⟩
