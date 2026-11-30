import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1

-- Step oeis-a292084.R2.H2.R1.H2.R1.H1: if 5n - 3 is prime, n > 1, and 3n - 2 is composite, q = 5 is a witness.
-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1_H2_R1.H1 := by
  intro n hn _ hp
  refine ⟨5 * n - 3, ?_, ?_⟩
  · refine ⟨hp, 5, ?_, ?_⟩
    · decide
    · have : 2 * (5 * n - 3) + 1 = (2 * n - 1) * 5 := by omega
      simpa using this
  · have : 5 * n - 3 ≤ 4 * n ^ 2 - 5 * n + 1 := by
      have h5 : 5 * n ≤ 4 * n ^ 2 := by nlinarith
      have h3 : 3 ≤ 5 * n := by omega
      zify [h3, h5]
      nlinarith
    exact this
