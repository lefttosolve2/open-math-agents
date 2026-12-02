import OMAStatements.S_mo_201773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201773.main := by
  intro X _ _ x
  constructor
  · intro hC
    obtain ⟨Z, hZ, hCZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hC
    have hxZ : x ∈ Z := hCZ mem_connectedComponent
    have hZC : Z ⊆ connectedComponent x :=
      hZ.1.isConnected.isPreconnected.subset_connectedComponent hxZ
    refine ⟨Z, hZ, hxZ, fun W hW hne => ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne'
    have hnon : (W ∩ Z).Nonempty := Set.nonempty_iff_ne_empty.mpr hne'
    have hU : IsPreconnected (W ∪ Z) :=
      hW.1.isConnected.isPreconnected.union' hnon hZ.1.isConnected.isPreconnected
    have hWC : W ∪ Z ⊆ connectedComponent x :=
      hU.subset_connectedComponent (Or.inr hxZ)
    have hWZ : W ⊆ Z := fun y hy => hCZ (hWC (Or.inl hy))
    exact hne (Set.Subset.antisymm hWZ (hW.2 hZ.1 hWZ))
  · rintro ⟨Z, hZ, hxZ, hdisj⟩
    have hZC : Z ⊆ connectedComponent x :=
      hZ.1.isConnected.isPreconnected.subset_connectedComponent hxZ
    set S : Set (Set X) := {W | W ∈ irreducibleComponents X ∧ W ≠ Z} with hS
    have hSfin : Set.Finite S :=
      (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset
        (fun W hW => hW.1)
    have hYc : IsClosed (⋃₀ S) :=
      Set.sUnion_eq_biUnion (s := S) ▸
        hSfin.isClosed_biUnion (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)
    have hZeq : Z = (⋃₀ S)ᶜ := by
      ext y
      constructor
      · intro hy hyS
        obtain ⟨W, hW, hyW⟩ := hyS
        exact Set.disjoint_left.mp (hdisj W hW.1 hW.2) hyW hy
      · intro hy
        by_contra hyZ
        have hyU : y ∈ ⋃₀ irreducibleComponents X := by
          rw [sUnion_irreducibleComponents]; trivial
        obtain ⟨W, hW, hyW⟩ := hyU
        exact hy ⟨W, ⟨hW, fun h => hyZ (h ▸ hyW)⟩, hyW⟩
    have hclopen : IsClopen Z := by
      refine ⟨isClosed_of_mem_irreducibleComponents Z hZ, ?_⟩
      rw [hZeq]; exact hYc.isOpen_compl
    have hCZ : connectedComponent x ⊆ Z := hclopen.connectedComponent_subset hxZ
    rw [Set.Subset.antisymm hCZ hZC]
    exact hZ.1
