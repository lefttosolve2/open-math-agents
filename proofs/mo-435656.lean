import OMAStatements.S_mo_435656

open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · rintro G _ ⟨c, hc⟩
    have h1 : c = 1 := by simpa using (hc 1 1).symm
    apply (commutator_eq_bot_iff G).mpr
    exact ⟨⟨fun a b =>
      commutatorElement_eq_one_iff_mul_comm.mp ((hc a b).trans h1)⟩⟩
  · simp
