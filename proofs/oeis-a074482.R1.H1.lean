import OMAReductions.R_oeis_a074482_R1

-- Step oeis-a074482.R1.H1: hypothesis H1 of reduction oeis-a074482.R1
-- Credit: @Asynonymous
-- H1 := ∀ n : ℕ, n ≤ 15 → ∃ j : ℕ, j < 400 ∧ b n (j + 1) % (j + 1 + n) = b n (j + 1) / (j + 1 + n)

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨396, by decide, by decide⟩
  · exact ⟨395, by decide, by decide⟩
  · exact ⟨394, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨10, by decide, by decide⟩
  · exact ⟨9, by decide, by decide⟩
  · exact ⟨24, by decide, by decide⟩
  · exact ⟨23, by decide, by decide⟩
  · exact ⟨28, by decide, by decide⟩
  · exact ⟨13, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨25, by decide, by decide⟩
  · exact ⟨24, by decide, by decide⟩
  · exact ⟨9, by decide, by decide⟩
  · exact ⟨6, by decide, by decide⟩
  · exact ⟨15, by decide, by decide⟩

