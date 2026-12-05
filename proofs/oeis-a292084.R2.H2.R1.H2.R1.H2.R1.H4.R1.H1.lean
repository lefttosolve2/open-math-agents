import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1_H4_R1

-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn h3 h5 _ _ _ hp
  have hbig : 5 ≤ n := by
    by_contra h
    have : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact h5 (by decide)
    · exact h3 (by decide)
    · exact h5 (by decide)
  refine ⟨17 * n - 9, ?_, ?_⟩
  · refine ⟨hp, 17, ?_, ?_⟩
    · decide
    · have : 2 * (17 * n - 9) + 1 = (2 * n - 1) * 17 := by omega
      simpa using this
  · have : 17 * n - 9 ≤ 4 * n ^ 2 - 5 * n + 1 := by
      have hb : 5 * n ≤ 4 * n ^ 2 := by nlinarith
      have hs : 9 ≤ 17 * n := by omega
      zify [hs, hb, hbig]
      nlinarith
    exact this

-- ci recheck
