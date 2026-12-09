import OMAReductions.R_oeis_a304943_R1_H2_R1

open OMA.S_oeis_a304943 in
theorem OMA.solution : OMA.R_oeis_a304943_R1_H2_R1.H1 := by
  intro n h1 h2 _
  obtain ⟨k, -, hk⟩ : ∃ k ∈ [2, 4, 5, 6, 7, 8, 10],
      0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
    interval_cases n <;> decide +kernel
  exact ⟨k, hk⟩
