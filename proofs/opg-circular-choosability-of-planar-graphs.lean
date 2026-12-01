import OMAStatements.S_opg_circular_choosability_of_planar_graphs

-- Proof of the ordinary list-colouring threshold of K_4.

namespace OMA.Solution_opg_circular_choosability_of_planar_graphs

private lemma card_sdiff_pos {α : Type*} [DecidableEq α] {s t : Finset α}
    (ht : t.card < s.card) : (s \ t).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hsub : s ⊆ t := Finset.sdiff_eq_empty_iff_subset.mp hemp
  have hle : s.card ≤ t.card := Finset.card_le_card hsub
  omega

private theorem main_proof : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  refine ⟨?_, ?_⟩
  · intro p L hL
    have h0 : 0 < (L 0).card := by have := hL 0; omega
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp h0
    have h1 : ({c0} : Finset (Fin p)).card < (L 1).card := by
      have := hL 1
      simp only [Finset.card_singleton]
      omega
    obtain ⟨c1, hc1⟩ := card_sdiff_pos h1
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hc1
    have h2 : ({c0, c1} : Finset (Fin p)).card < (L 2).card := by
      have := hL 2
      have hle : ({c0, c1} : Finset (Fin p)).card ≤ 2 :=
        (Finset.card_insert_le c0 {c1}).trans (by simp)
      omega
    obtain ⟨c2, hc2⟩ := card_sdiff_pos h2
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc2
    have h3 : ({c0, c1, c2} : Finset (Fin p)).card < (L 3).card := by
      have := hL 3
      have hle : ({c0, c1, c2} : Finset (Fin p)).card ≤ 3 :=
        (Finset.card_insert_le c0 {c1, c2}).trans
          (Nat.add_le_add_right ((Finset.card_insert_le c1 {c2}).trans (by simp)) 1)
      omega
    obtain ⟨c3, hc3⟩ := card_sdiff_pos h3
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_or] at hc3
    refine ⟨![c0, c1, c2, c3], ?_, ?_⟩
    · intro v
      fin_cases v
      · exact hc0
      · exact hc1.1
      · exact hc2.1
      · exact hc3.1
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
      · exact absurd hab.symm hc1.2
      · exact absurd hab.symm hc2.2.1
      · exact absurd hab.symm hc3.2.1
      · exact absurd hab hc1.2
      · exact absurd hab.symm hc2.2.2
      · exact absurd hab.symm hc3.2.2.1
      · exact absurd hab hc2.2.1
      · exact absurd hab hc2.2.2
      · exact absurd hab.symm hc3.2.2.2
      · exact absurd hab hc3.2.1
      · exact absurd hab hc3.2.2.1
      · exact absurd hab hc3.2.2.2
  · rintro ⟨c, hc⟩
    have hle := Fintype.card_le_of_injective c hc
    simp at hle

end OMA.Solution_opg_circular_choosability_of_planar_graphs

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main :=
  OMA.Solution_opg_circular_choosability_of_planar_graphs.main_proof
