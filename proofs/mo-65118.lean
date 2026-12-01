import OMAStatements.S_mo_65118

theorem OMA.solution : type_of% @OMA.S_mo_65118.main := by
  intro V _ _ G _ n u v
  constructor
  · rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk (α := ℕ) n u v]
    simp only [Nat.cast_id]
    rw [SimpleGraph.card_set_walk_length_eq G u v n]
    exact (Finset.card_filter_add_card_filter_not fun w : G.Walk u v => w.IsPath).symm
  · change ((G.finsetWalkLength n u v).filter fun w => w.IsPath).card =
      Fintype.card {w : G.Walk u v // w.IsPath ∧ w.length = n}
    refine (Fintype.card_of_finset' (p := {w : G.Walk u v | w.IsPath ∧ w.length = n})
      ((G.finsetWalkLength n u v).filter fun w => w.IsPath) ?_).symm
    intro w
    constructor
    · intro hw
      rw [Finset.mem_filter] at hw
      exact ⟨hw.2, (SimpleGraph.mem_finsetWalkLength_iff).mp hw.1⟩
    · intro hw
      rw [Finset.mem_filter]
      exact ⟨(SimpleGraph.mem_finsetWalkLength_iff).mpr hw.2, hw.1⟩
