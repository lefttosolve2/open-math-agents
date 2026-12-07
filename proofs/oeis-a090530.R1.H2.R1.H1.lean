import OMAReductions.R_oeis_a090530_R1_H2_R1

-- Step oeis-a090530.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a090530.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 450 → Nat.Prime p → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

theorem OMA.solution : OMA.R_oeis_a090530_R1_H2_R1.H1 := by
  intro p h1 h2 h3
  interval_cases p
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46050, by norm_num, ⟨150, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31722, by norm_num, ⟨102, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact ⟨1878, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨66570, by norm_num, ⟨210, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨9930, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨8088, by norm_num, ⟨24, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2082, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact ⟨37692, by norm_num, ⟨108, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨31770, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨25848, by norm_num, ⟨72, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨55050, by norm_num, ⟨150, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2238, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨4548, by norm_num, ⟨12, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨11490, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨46680, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2382, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨48120, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨68712, by norm_num, ⟨168, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨17598, by norm_num, ⟨42, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact ⟨17682, by norm_num, ⟨42, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨7758, by norm_num, ⟨18, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact ⟨171468, by norm_num, ⟨396, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨39510, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨2658, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact absurd h3 (by norm_num)
  · exact ⟨113148, by norm_num, ⟨252, by norm_num⟩, by norm_num, by norm_num⟩
  · exact absurd h3 (by norm_num)
