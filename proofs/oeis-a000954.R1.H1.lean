import OMAReductions.R_oeis_a000954_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a000954_R1.H1 := by
  intro n _ he _
  obtain ⟨k, rfl⟩ := he
  have h2 : 2 ≤ k := by omega
  have h3 : k ≤ 501 := by omega
  refine (?_ : ∃ p ∈ [2, 3, 5, 7, 11, 17, 31, 53, 109, 163], _).elim fun p h => ⟨p, k + k - p, h.2⟩
  interval_cases k <;> norm_num
