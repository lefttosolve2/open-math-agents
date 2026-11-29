import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1

-- Credit: @dogaozden

theorem OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H1_holds :
    OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1.H1 := by
  intro V _ _ G k hk hP hdisj
  classical
  set T : Finset (Finset V) := Finset.univ.filter (fun t => G.IsNClique 3 t) with hTdef
  have hT : T.card ≤ k := by
    refine hP T (fun t ht => (Finset.mem_filter.1 ht).2) ?_
    intro t ht s hs hts
    exact hdisj t s (Finset.mem_filter.1 ht).2 (Finset.mem_filter.1 hs).2 hts
  have hex : ∀ t : T, ∃ a b : V, a ∈ (t : Finset V) ∧ b ∈ (t : Finset V) ∧ a ≠ b := by
    rintro ⟨t, ht⟩
    have ht' : G.IsNClique 3 t := (Finset.mem_filter.1 ht).2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht'.card_eq
    exact ⟨a, b, by simp, by simp, hab⟩
  let g : T → Sym2 V := fun t => s((hex t).choose, (hex t).choose_spec.choose)
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · calc (Finset.univ.image g).card ≤ (Finset.univ : Finset T).card := Finset.card_image_le
      _ = T.card := by simp
      _ ≤ 2 * k := by omega
  · intro u hu
    have huG : G.IsNClique 3 u := hu.mono (SimpleGraph.deleteEdges_le _)
    have huT : u ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, huG⟩
    obtain ⟨ha, hb, hab⟩ := (hex ⟨u, huT⟩).choose_spec.choose_spec
    have hadj := hu.1 ha hb hab
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨u, huT⟩, Finset.mem_univ _, rfl⟩))
