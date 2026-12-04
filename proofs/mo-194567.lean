import OMAStatements.S_mo_194567

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  constructor
  · exact (G.card_neighborSet_eq_degree v).trans (h.regular.degree_eq v)
  · intro w
    let e : (G.induce (G.neighborSet v)).neighborSet w ≃ G.commonNeighbors v w.val :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val.property, x.property⟩⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    exact (Fintype.card_congr e).trans (h.of_adj v w.val w.property)
