import OMAStatements.S_mo_435656

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · rintro G _ ⟨c, hc⟩
    have he : c = 1 := by simpa using (hc 1 1).symm
    apply le_bot_iff.mp
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    exact (hc a b).trans he
  · simp
