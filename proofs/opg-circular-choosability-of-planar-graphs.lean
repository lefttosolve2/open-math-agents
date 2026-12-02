import OMAStatements.S_opg_circular_choosability_of_planar_graphs

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    have h0 : (L 0).Nonempty := Finset.card_pos.mp (by have := hL 0; omega)
    rcases h0 with ⟨c0, hc0⟩
    have h1 : ((L 1).erase c0).Nonempty := Finset.card_pos.mp (by
      have := hL 1; have := Finset.pred_card_le_card_erase (s := L 1) (a := c0); omega)
    rcases h1 with ⟨c1, hc1⟩
    have h2 : (((L 2).erase c0).erase c1).Nonempty := Finset.card_pos.mp (by
      have := hL 2
      have := Finset.pred_card_le_card_erase (s := L 2) (a := c0)
      have := Finset.pred_card_le_card_erase (s := (L 2).erase c0) (a := c1)
      omega)
    rcases h2 with ⟨c2, hc2⟩
    have h3 : ((((L 3).erase c0).erase c1).erase c2).Nonempty := Finset.card_pos.mp (by
      have := hL 3
      have := Finset.pred_card_le_card_erase (s := L 3) (a := c0)
      have := Finset.pred_card_le_card_erase (s := (L 3).erase c0) (a := c1)
      have := Finset.pred_card_le_card_erase (s := ((L 3).erase c0).erase c1) (a := c2)
      omega)
    rcases h3 with ⟨c3, hc3⟩
    simp only [Finset.mem_erase] at hc1 hc2 hc3
    refine ⟨![c0, c1, c2, c3], ?_, ?_⟩
    · intro v
      fin_cases v
      · exact hc0
      · exact hc1.2
      · exact hc2.2.2
      · exact hc3.2.2.2
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
  · rintro ⟨c, hc⟩
    have h := Fintype.card_le_of_injective c hc
    norm_num at h
