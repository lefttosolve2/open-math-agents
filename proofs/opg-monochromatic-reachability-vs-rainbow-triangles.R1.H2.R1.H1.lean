import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Monochromatic reachability in transitive tournaments

In a finite tournament with no directed triangle, a vertex `v` of maximum out-degree beats every
other vertex `w` (otherwise `w` beats `v` and all out-neighbors of `v`, contradicting maximality),
so `v` reaches every `w ≠ v` in one monochromatic step.
-/

open scoped Classical

theorem OMA.solution :
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1.H1 := by
  intro V _ _ G col hT _ htri
  right
  let out : V → Finset V := fun x => Finset.univ.filter (fun y => G.Adj x y)
  obtain ⟨v, _, hvmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun x => (out x).card) Finset.univ_nonempty
  refine ⟨v, fun w hwv => ?_⟩
  have hvw : G.Adj v w := by
    by_contra hnvw
    have hwv_adj : G.Adj w v := (hT.2 w v hwv).mpr hnvw
    have hsub : insert v (out v) ⊆ out w := fun z hz => by
      rcases (Finset.mem_insert).mp hz with hzv | hzv
      · rw [hzv]; exact (Finset.mem_filter).mpr ⟨Finset.mem_univ v, hwv_adj⟩
      · have hvz : G.Adj v z := ((Finset.mem_filter).mp hzv).2
        have hzw : z ≠ w := fun heq => hnvw (by rwa [heq] at hvz)
        refine (Finset.mem_filter).mpr ⟨Finset.mem_univ z, ?_⟩
        by_contra hnwz
        exact htri ⟨v, z, w, hvz, (hT.2 z w hzw).mpr hnwz, hwv_adj⟩
    have hvnot : v ∉ out v := fun h => hT.1 v ((Finset.mem_filter).mp h).2
    have hcard : (out v).card + 1 ≤ (out w).card := by
      rw [← Finset.card_insert_of_notMem hvnot]; exact Finset.card_le_card hsub
    have := hvmax w (Finset.mem_univ w); omega
  exact ⟨col v w, Relation.TransGen.single ⟨hvw, rfl⟩⟩
