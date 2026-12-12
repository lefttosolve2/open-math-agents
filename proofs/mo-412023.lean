import OMAStatements.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  have hker : ∀ H : Subgroup G, ⁅H, H⁆ = ⊥ := by
    intro H
    rw [eq_bot_iff]
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a b)
  have hder : ∀ n, derivedSeries G (n+1) = ⊥ := by
    intro n
    show ⁅derivedSeries G n, derivedSeries G n⁆ = ⊥
    exact hker _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [hder n]
  simp
