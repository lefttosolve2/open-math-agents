import OMAReductions.R_oeis_a054978_R1

-- Step oeis-a054978.R1.H2: hypothesis H2 of reduction oeis-a054978.R1

/-! RESEARCH ATTEMPT (local). Every stage of the lucky sieve lists only odd numbers (stage 0 is 2k+1 and later stages are subsequences), so all lucky numbers are odd; the first difference row is then even, and absolute differences of even numbers stay even, so every leading entry a(n) with n >= 1 is even. -/

open OMA.S_oeis_a054978 in
theorem OMA.a054978_sieve_odd : ∀ s k : ℕ, luckySieve s k % 2 = 1
  | 0, k => by simp [luckySieve]
  | s + 1, k => by
    simp only [luckySieve]
    exact OMA.a054978_sieve_odd s _

open OMA.S_oeis_a054978 in
theorem OMA.a054978_row_even : ∀ k j : ℕ, gilbreathRow (k + 1) j % 2 = 0
  | 0, j => by
    have h1 := OMA.a054978_sieve_odd (j + 1) (j + 1)
    have h2 := OMA.a054978_sieve_odd j j
    simp only [gilbreathRow, lucky] at *
    omega
  | k + 1, j => by
    have h1 := OMA.a054978_row_even k (j + 1)
    have h2 := OMA.a054978_row_even k j
    rw [gilbreathRow]
    omega

theorem OMA.solution : OMA.R_oeis_a054978_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact OMA.a054978_row_even m 0
