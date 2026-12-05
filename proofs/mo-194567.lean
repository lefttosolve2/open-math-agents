import OMAStatements.S_mo_194567

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.card_neighborSet_eq_degree]
    exact h.regular v
  · intro w
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    have hadj : G.Adj v w.1 := w.2
    have hc := h.of_adj v w.1 hadj
    rw [← hc]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun u => ⟨u.1.1, by
          have h1 : G.Adj v u.1.1 := u.1.2
          have h2 : G.Adj w.1 u.1.1 := u.2
          exact ⟨h1, h2⟩⟩
        invFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
        left_inv := fun u => rfl
        right_inv := fun u => rfl }
