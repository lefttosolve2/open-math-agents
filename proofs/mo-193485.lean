import OMAStatements.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · intro c r hr h
    obtain ⟨h0, h1⟩ := h
    have key : (1:ℝ) = |(1 - c) + (c - 0)| := by
      rw [show (1 - c) + (c - 0) = 1 - 0 by ring]
      norm_num
    have htri : |(1 - c) + (c - 0)| ≤ |1 - c| + |0 - c| := by
      have h := abs_add_le (1 - c) (c - 0)
      rwa [abs_sub_comm c 0] at h
    linarith [key, htri, h0, h1]
  · intro r hr
    exact ⟨0, 1, by simpa using hr, by simpa using hr⟩
