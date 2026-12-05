import OMAStatements.S_mo_435656

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · intro G inst ⟨c, hc⟩
    have hc1 : c = 1 := by simpa using (hc 1 1).symm
    apply le_antisymm _ bot_le
    change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ ⊥
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    simp only [Subgroup.mem_bot]
    simpa [hc1] using hc a b
  · simp