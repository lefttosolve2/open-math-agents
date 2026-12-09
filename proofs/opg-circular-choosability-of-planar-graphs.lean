import OMAStatements.S_opg_circular_choosability_of_planar_graphs

open OMA.S_opg_circular_choosability_of_planar_graphs


theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    classical
    have hall : ∀ s : Finset (Fin 4), s.card ≤ (s.biUnion L).card := by
      intro s
      by_cases hs : s.Nonempty
      · have h4 : 4 ≤ (s.biUnion L).card := by
          obtain ⟨v, hv⟩ := hs
          calc
            4 ≤ (L v).card := hL v
            _ ≤ (s.biUnion L).card :=
              Finset.card_le_card (Finset.subset_biUnion_of_mem L hv)
        have hs4 : s.card ≤ 4 := by
          simpa using Finset.card_le_univ s
        exact le_trans hs4 h4
      · have hs0 : s.card = 0 := by
          rw [Finset.card_eq_zero]
          exact Finset.not_nonempty_iff_eq_empty.mp hs
        simp [hs0]
    obtain ⟨c, hc_inj, hc_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    exact ⟨c, hc_mem, hc_inj⟩
  · rintro ⟨c, hc⟩
    have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) :=
      Fintype.card_le_of_injective c hc
    norm_num at hcard
