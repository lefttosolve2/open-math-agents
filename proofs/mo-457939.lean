import OMAStatements.S_mo_457939

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  obtain ⟨i, hiN, hi⟩ := neg N
  obtain ⟨j, hji, hj⟩ := pos i
  have hex : ∃ k, i ≤ k ∧ 0 ≤ f k := ⟨j, hji, le_of_lt hj⟩
  let k := Nat.find hex
  obtain ⟨hik, hk⟩ : i ≤ k ∧ 0 ≤ f k := Nat.find_spec hex
  have hik' : i < k := by
    refine lt_of_le_of_ne hik ?_
    intro heq
    rw [← heq] at hk
    omega
  have hprev : f (k - 1) < 0 := by
    apply lt_of_not_ge
    intro hnonneg
    exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hnonneg⟩
  have hs := step (k - 1)
  have hsucc : k - 1 + 1 = k := by omega
  rw [hsucc] at hs
  exact ⟨k, le_trans hiN hik, le_antisymm (by omega) hk⟩
