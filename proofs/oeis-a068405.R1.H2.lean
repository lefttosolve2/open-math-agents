import OMAReductions.R_oeis_a068405_R1

theorem OMA.solution : OMA.R_oeis_a068405_R1.H2 := by
  intro p hp
  by_cases h : p ∣ 90
  · refine ⟨1, fun hd => hp.ne_one (Nat.dvd_one.mp ?_)⟩
    have hg : Nat.gcd 90 3689 = 1 := by decide
    have h1 := Nat.dvd_gcd h (show p ∣ 3689 by simpa using hd)
    rw [hg] at h1
    exact h1
  · exact ⟨0, by simpa using h⟩
