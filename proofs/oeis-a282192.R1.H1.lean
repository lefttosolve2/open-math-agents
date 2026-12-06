import OMAReductions.R_oeis_a282192_R1

private def T := [26, 33, 22, 35, 55, 6, 14, 77, 10, 15, 39, 34, 38, 143]

theorem OMA.solution : OMA.R_oeis_a282192_R1.H1 := by
  have : ∀ n < 301, 30 < n → ∃ i < 14, T[i]! + 2 ≤ n ∧ (n - T[i]!).Prime ∧ Squarefree T[i]! ∧ T[i]!.primeFactorsList.length = 2 := by
    decide +kernel
  intro n h c
  obtain ⟨i, -, a, b, d⟩ := this n (by omega) c
  exact ⟨_, _, b, d, by omega⟩
