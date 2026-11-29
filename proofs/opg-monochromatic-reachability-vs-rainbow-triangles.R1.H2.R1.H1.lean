import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1

-- Credit: @dogaozden

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

theorem OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1.H1_holds :
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1.H1 := by
  intro V _ _ G col hT _ hno
  classical
  let out : V → Finset V := fun u => Finset.univ.filter (fun x => G.Adj u x)
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (fun u => (out u).card)
    Finset.univ_nonempty
  right
  refine ⟨v, fun w hw => ⟨col v w, Relation.TransGen.single ⟨?_, rfl⟩⟩⟩
  by_contra hvw
  have hwv : G.Adj w v := (hT.2 w v hw).mpr hvw
  have hsub : out v ⊆ out w := by
    intro x hx
    have hvx : G.Adj v x := (Finset.mem_filter.1 hx).2
    have hxw : x ≠ w := by
      rintro rfl
      exact hvw hvx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hwx
    have hxw' : G.Adj x w := (hT.2 x w hxw).mpr hwx
    exact hno ⟨v, x, w, hvx, hxw', hwv⟩
  have hss : out v ⊂ out w := by
    refine (Finset.ssubset_iff_of_subset hsub).2 ⟨v, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hwv⟩
    · intro hvv
      exact hT.1 v (Finset.mem_filter.1 hvv).2
  have h1 := Finset.card_lt_card hss
  have h2 := hv w (Finset.mem_univ w)
  omega
