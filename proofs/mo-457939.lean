import OMAStatements.S_mo_457939

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step hneg hpos N
  obtain ⟨i, hiN, hfi⟩ := hneg N
  obtain ⟨j, hji, hfj⟩ := hpos i
  have hreach : ∀ d : ℕ, 0 ≤ f (i + d) → ∃ k, i ≤ k ∧ k ≤ i + d ∧ f k = 0 := by
    intro d
    induction d with
    | zero =>
      intro h0
      rw [add_zero] at h0
      omega
    | succ d ih =>
      intro h0
      by_cases hd : 0 ≤ f (i + d)
      · obtain ⟨k, hik, hkd, hfk⟩ := ih hd
        exact ⟨k, hik, by omega, hfk⟩
      · have hstep := step (i + d)
        have hzero : f (i + (d + 1)) = 0 := by
          have : i + (d + 1) = (i + d) + 1 := by omega
          rw [this] at h0 ⊢
          omega
        exact ⟨i + (d + 1), by omega, le_rfl, hzero⟩
  obtain ⟨k, hik, _, hfk⟩ := hreach (j - i) (by
    have : i + (j - i) = j := by omega
    rw [this]; omega)
  exact ⟨k, by omega, hfk⟩
