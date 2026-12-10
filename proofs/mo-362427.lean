import OMAStatements.S_mo_362427

open OMA.S_mo_362427

namespace OMA.P_mo_362427

theorem edges_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, G.degree v = 2) : G.edgeFinset.card = Fintype.card V := by
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  omega

theorem card_ge {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : CircleFlag G) : 4 ≤ Fintype.card V := by
  classical
  obtain ⟨hc, hd, ht⟩ := hG
  obtain ⟨v⟩ := hc.nonempty
  have h1 := hd v
  rw [SimpleGraph.degree, Finset.card_eq_two] at h1
  obtain ⟨a, b, hab, hN⟩ := h1
  have hva : G.Adj v a := by
    rw [← SimpleGraph.mem_neighborFinset, hN]; simp
  have hvb : G.Adj v b := by
    rw [← SimpleGraph.mem_neighborFinset, hN]; simp
  have h2 := hd a
  rw [SimpleGraph.degree, Finset.card_eq_two] at h2
  obtain ⟨x, y, hxy, hN2⟩ := h2
  have hav : v ∈ G.neighborFinset a := by
    rw [SimpleGraph.mem_neighborFinset]; exact hva.symm
  rw [hN2] at hav
  -- find c, a neighbor of a different from v
  have hc : ∃ c, G.Adj a c ∧ c ≠ v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hav
    rcases hav with h | h
    · refine ⟨y, ?_, ?_⟩
      · rw [← SimpleGraph.mem_neighborFinset, hN2]; simp
      · rw [h]; exact fun e => hxy e.symm
    · refine ⟨x, ?_, ?_⟩
      · rw [← SimpleGraph.mem_neighborFinset, hN2]; simp
      · rw [h]; exact hxy
  obtain ⟨c, hac, hcv⟩ := hc
  have hcb : c ≠ b := by
    rintro rfl
    exact ht v a c hva hac hvb.symm
  have hca : c ≠ a := fun e => hac.ne e.symm
  have hav' : a ≠ v := fun e => hva.ne e.symm
  have hbv : b ≠ v := fun e => hvb.ne e.symm
  have hsub : ({v, a, b, c} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair hcb.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, fun e => hca e.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hav' e.symm, fun e => hbv e.symm, fun e => hcv e.symm⟩
  calc 4 = ({v, a, b, c} : Finset V).card := hsub.symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

end OMA.P_mo_362427

theorem OMA.solution : type_of% @OMA.S_mo_362427.main := by
  refine ⟨⟨SimpleGraph.cycleGraph 4, inferInstance, ?_, ?_⟩, ?_⟩
  · refine ⟨SimpleGraph.cycleGraph_connected, fun v => SimpleGraph.cycleGraph_degree_three_le, ?_⟩
    decide
  · rw [OMA.P_mo_362427.edges_eq _ (fun v => SimpleGraph.cycleGraph_degree_three_le)]
    simp
  · intro V _ G _ hG
    have h4 := OMA.P_mo_362427.card_ge G hG
    exact ⟨h4, (OMA.P_mo_362427.edges_eq G hG.2.1).symm ▸ h4⟩
