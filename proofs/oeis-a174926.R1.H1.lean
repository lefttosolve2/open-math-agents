import OMAReductions.R_oeis_a174926_R1

/-! Step `oeis-a174926.R1.H1`: for each `n ≤ 5` there is a prime whose decimal expansion
contains `n^2` contiguously with all other digits in `{0, 1, 4, 9}`.
Witnesses: `11, 11, 41, 19, 1601, 251` for `n = 0, …, 5`. -/

theorem OMA.solution : OMA.R_oeis_a174926_R1.H1 := by
  intro n hn
  interval_cases n
  · refine ⟨11, by norm_num, ?_⟩
    refine ⟨[1], [1], ?_, ?_, ?_⟩
    · simp [OMA.S_oeis_a174926.decimalDigits]
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
  · refine ⟨11, by norm_num, ?_⟩
    refine ⟨[], [1], ?_, ?_, ?_⟩
    · simp [OMA.S_oeis_a174926.decimalDigits]
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
  · refine ⟨41, by norm_num, ?_⟩
    refine ⟨[], [1], ?_, ?_, ?_⟩
    · simp [OMA.S_oeis_a174926.decimalDigits]
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
  · refine ⟨19, by norm_num, ?_⟩
    refine ⟨[1], [], ?_, ?_, ?_⟩
    · simp [OMA.S_oeis_a174926.decimalDigits]
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
  · refine ⟨1601, by norm_num, ?_⟩
    refine ⟨[], [0, 1], ?_, ?_, ?_⟩
    · simp [OMA.S_oeis_a174926.decimalDigits]
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
  · refine ⟨251, by norm_num, ?_⟩
    refine ⟨[], [1], ?_, ?_, ?_⟩
    · simp [OMA.S_oeis_a174926.decimalDigits]
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
    · simp only [OMA.S_oeis_a174926.isSquareDigit]; decide
