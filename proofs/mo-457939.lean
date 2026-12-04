import OMAStatements.S_mo_457939

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  obtain ⟨i, hNi, hi⟩ := neg N
  obtain ⟨j, hij, hj⟩ := pos i
  have h : ∃ j, i ≤ j ∧ 0 ≤ f j := ⟨j,hij,hj.le⟩
  let k := Nat.find h
  have hk : i ≤ k ∧ 0 ≤ f k := Nat.find_spec h
  have hik : i < k := by
    apply lt_of_le_of_ne hk.1
    intro he
    have hzero := hk.2
    rw [← he] at hzero
    omega
  have hprev : ¬ (i ≤ k-1 ∧ 0 ≤ f (k-1)) := Nat.find_min h (show k-1 < k by omega)
  have hs := step (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hs
  exact ⟨k, hNi.trans hk.1, by omega⟩
