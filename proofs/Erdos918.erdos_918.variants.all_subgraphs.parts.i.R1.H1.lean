import OMAReductions.R_Erdos918_erdos_918_variants_all_subgraphs_parts_i_R1

/-!
Proof of `H1` for `Erdos918.erdos_918.variants.all_subgraphs.parts.i.R1`.
-/

open scoped Cardinal

private lemma subgraph_chromaticCardinal_le_induce {V : Type u} (G : SimpleGraph V)
    (H : G.Subgraph) :
    H.coe.chromaticCardinal ≤ (G.induce H.verts).chromaticCardinal := by
  let f : H.coe →g G.induce H.verts :=
    { toFun := fun v => ⟨v.1, v.2⟩
      map_rel' := fun hadj => H.adj_sub hadj }
  refine csInf_le_csInf (OrderBot.bddBelow _) ?_ ?_
  · refine ⟨#(H.verts), H.verts, rfl, ⟨SimpleGraph.Coloring.mk id fun h => ?_⟩⟩
    exact G.ne_of_adj h
  · rintro κ ⟨C, rfl, ⟨c⟩⟩
    exact ⟨C, rfl, ⟨c.comp f⟩⟩

theorem OMA.solution :
    OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_i_R1.H1.{u} := by
  rintro ⟨V, G, hV, hG, hsub⟩
  refine ⟨V, G, hV, hG, fun H hH => ?_⟩
  exact (subgraph_chromaticCardinal_le_induce G H).trans (hsub H.verts hH)
