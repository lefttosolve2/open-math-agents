import OMAReductions.R_Green23_green_23_R2

theorem OMA.solution : OMA.R_Green23_green_23_R2.H2 := by
  intro n b s hb h
  have hdvd : b ^ 2 ∣ s ^ 2 := ⟨n, by rw [← h]; ring⟩
  obtain ⟨r, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp hdvd
  refine ⟨r, ?_⟩
  have hb2 : 0 < b ^ 2 := by positivity
  exact Nat.eq_of_mul_eq_mul_right hb2 (by rw [h]; ring)
