import OMAStatements.S_mo_201773

open Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_201773.main := by
  intro X _ _ x
  constructor
  · intro h
    have sub := irreducibleComponent_subset_connectedComponent (x := x)
    have eqc : connectedComponent x = irreducibleComponent x :=
      eq_irreducibleComponent h.isPreirreducible sub
    refine ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
      mem_irreducibleComponent, ?_⟩
    intro W hW hne
    rw [Set.disjoint_left]
    intro y hy hyZ
    have hc : y ∈ connectedComponent x := sub hyZ
    have hw : W ⊆ connectedComponent x := by
      rw [connectedComponent_eq hc]
      exact hW.1.isConnected.subset_connectedComponent hy
    exact hne ((Subset.antisymm hw (hW.2 h hw)).trans eqc)
  · rintro ⟨Z, hZ, hx, hdis⟩
    let others := irreducibleComponents X \ {Z}
    have hclosed : IsClosed (⋃₀ others) := by
      rw [sUnion_eq_biUnion]
      change IsClosed (⋃ W ∈ irreducibleComponents X \ {Z}, W)
      exact
        (NoetherianSpace.finite_irreducibleComponents (α := X)).sdiff.isClosed_biUnion
          (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)
    have hcompl : (⋃₀ others)ᶜ = Z := by
      ext y
      constructor
      · intro hy
        have hall : y ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
        obtain ⟨W, hW, hyW⟩ := mem_sUnion.mp hall
        by_contra hn
        have hne : W ≠ Z := fun e => hn (e ▸ hyW)
        exact hy (mem_sUnion.mpr ⟨W, ⟨hW, by simpa using hne⟩, hyW⟩)
      · intro hy hy'
        obtain ⟨W, hW, hyW⟩ := mem_sUnion.mp hy'
        exact Set.disjoint_left.mp (hdis W hW.1 (by simpa using hW.2)) hyW hy
    have hclopen : IsClopen Z :=
      ⟨isClosed_of_mem_irreducibleComponents Z hZ, hcompl ▸ hclosed.isOpen_compl⟩
    have eqc : connectedComponent x = Z :=
      Subset.antisymm
        (isPreconnected_connectedComponent.subset_isClopen hclopen
          ⟨x, mem_connectedComponent, hx⟩)
        (hZ.1.isConnected.subset_connectedComponent hx)
    exact eqc.symm ▸ hZ.1
