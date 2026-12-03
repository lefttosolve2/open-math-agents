import OMAStatements.S_mo_457939

namespace OMA.P_mo_457939

theorem solution : type_of% @OMA.S_mo_457939.main := by
  intro f step hneg hpos N
  obtain ⟨i, hiN, hfi⟩ := hneg N
  obtain ⟨j, hji, hfj⟩ := hpos i
  have hex : ∃ m : ℕ, i ≤ m ∧ 0 ≤ f m := ⟨j, hji, hfj.le⟩
  classical
  let k := Nat.find hex
  have hk_spec : i ≤ k ∧ 0 ≤ f k := Nat.find_spec hex
  have hk_ne : k ≠ i := by
    intro heq
    rw [heq] at hk_spec
    omega
  have hk_gt : i < k := lt_of_le_of_ne hk_spec.1 hk_ne.symm
  have hprev_lt : f (k - 1) < 0 := by
    by_contra hge
    push_neg at hge
    have hlt : k - 1 < k := by omega
    exact Nat.find_min hex hlt ⟨by omega, hge⟩
  have hstep' : f k ≤ f (k - 1) + 1 := by
    have hk1 : k - 1 + 1 = k := by omega
    simpa [hk1] using step (k - 1)
  exact ⟨k, le_trans hiN hk_spec.1, by omega⟩

end OMA.P_mo_457939

theorem OMA.solution : type_of% @OMA.S_mo_457939.main :=
  OMA.P_mo_457939.solution
