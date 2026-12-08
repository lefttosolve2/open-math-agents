import OMAStatements.S_oeis_a197170

lemma nfd {k : ℕ} (hk : Squarefree k) : ¬ 4 ∣ k := fun h4 => by
  have hu : (2 : ℕ) = 1 := Nat.isUnit_iff.mp (hk 2 h4)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a197170.main) := by
  intro h
  obtain ⟨k, x, y, _, hsq, _, hg⟩ := h 4 (by norm_num)
  apply nfd hsq
  rw [← hg]
  exact Nat.gcd_dvd_left _ _
