import OMAReductions.R_oeis_a400795_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a400795_R1_H2_R1.H2 := by
  intro r hr
  by_cases h : r = 5
  · subst r
    exact ⟨1, by decide⟩
  · refine ⟨0, ?_⟩
    norm_num
    intro hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with e | e
    · exact hr.ne_one e
    · exact h e
