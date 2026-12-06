import OMAStatements.S_opg_circular_choosability_of_planar_graphs

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  refine ⟨?_, ?_⟩
  · intro p L hL
    have h0 : (L 0).Nonempty := Finset.card_pos.mp (by have := hL 0; omega)
    obtain ⟨c0, hc0⟩ := h0
    have h1 : ((L 1).erase c0).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_erase_le (a := c0) (s := L 1)
      have hge := Finset.pred_card_le_card_erase (a := c0) (s := L 1)
      have := hL 1; omega
    obtain ⟨c1, hc1⟩ := h1
    have h2 : (((L 2).erase c0).erase c1).Nonempty := by
      rw [← Finset.card_pos]
      have hge1 := Finset.pred_card_le_card_erase (a := c0) (s := L 2)
      have hge2 := Finset.pred_card_le_card_erase (a := c1) (s := (L 2).erase c0)
      have := hL 2; omega
    obtain ⟨c2, hc2⟩ := h2
    have h3 : ((((L 3).erase c0).erase c1).erase c2).Nonempty := by
      rw [← Finset.card_pos]
      have hge1 := Finset.pred_card_le_card_erase (a := c0) (s := L 3)
      have hge2 := Finset.pred_card_le_card_erase (a := c1) (s := (L 3).erase c0)
      have hge3 := Finset.pred_card_le_card_erase (a := c2) (s := ((L 3).erase c0).erase c1)
      have := hL 3; omega
    obtain ⟨c3, hc3⟩ := h3
    have hne10 : c1 ≠ c0 := (Finset.mem_erase.mp hc1).1
    have hne21 : c2 ≠ c1 := (Finset.mem_erase.mp hc2).1
    have hne20 : c2 ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).1
    have hne32 : c3 ≠ c2 := (Finset.mem_erase.mp hc3).1
    have hne31 : c3 ≠ c1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc3).2).1
    have hne30 : c3 ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc3).2).2).1
    let c : Fin 4 → Fin p := ![c0, c1, c2, c3]
    refine ⟨c, ?_, ?_⟩
    · intro v
      fin_cases v
      · exact hc0
      · exact (Finset.mem_erase.mp hc1).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc3).2).2).2
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp [c] at huv ⊢
      all_goals first | rfl | exact absurd huv hne10.symm | exact absurd huv hne20.symm | exact absurd huv hne30.symm | exact absurd huv hne10 | exact absurd huv hne21.symm | exact absurd huv hne31.symm | exact absurd huv hne20 | exact absurd huv hne21 | exact absurd huv hne32.symm | exact absurd huv hne30 | exact absurd huv hne31 | exact absurd huv hne32
  · rintro ⟨c, hc⟩
    have hle := Fintype.card_le_of_injective c hc
    simp at hle
