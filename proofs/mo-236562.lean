import OMAStatements.S_mo_236562

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hfix p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have : p = c := by
      rw [← h0 p, show (0:ℝ) = -t + t by ring, hadd, ht, hfix c hc]
    rw [this]
    exact hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
