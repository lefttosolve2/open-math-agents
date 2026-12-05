import OMAStatements.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  constructor
  · intro hx
    have hbot : ∀ n : ℕ, 1 ≤ n → derivedSeries G n = ⊥ := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      induction m with
      | zero =>
        rw [derivedSeries_succ, derivedSeries_zero, eq_bot_iff]
        rw [Subgroup.commutator_le]
        intro a _ b _
        rw [Subgroup.mem_bot, commutatorElement_def]
        rw [mul_comm a b]
        group
      | succ m ih =>
        rw [derivedSeries_succ, ih (by omega), Subgroup.commutator_bot_left]
    rw [hbot k hk, Subgroup.mem_bot] at hx
    exact hx
  · rintro rfl
    exact Subgroup.one_mem _
