import OMAStatements.S_mo_191594
import Mathlib

open Set Topology

private theorem patch {P C : Type*} [TopologicalSpace P] [T2Space P] [LocallyCompactSpace P] [TotallyDisconnectedSpace P] [TopologicalSpace C] [T2Space C] [PreconnectedSpace C] (f : P → C) (hf : Continuous f) (ho : IsOpenMap f) (p : P) (c : C) : f p = c := by
  by_contra hn
  have hU : IsOpen (f ⁻¹' ({c}ᶜ : Set C)) := isClosed_singleton.isOpen_compl.preimage hf
  obtain ⟨L,hLc,hp,hLU⟩ := exists_compact_between (isCompact_singleton (x := p)) hU (singleton_subset_iff.mpr hn)
  obtain ⟨K,hK,hpK,hKL⟩ := loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open (hp (mem_singleton p)) isOpen_interior
  change IsClopen K at hK
  have hsub := hKL.trans interior_subset
  have hKc : IsCompact K := hLc.of_isClosed_subset hK.isClosed hsub
  have hh : IsClopen (f '' K) := ⟨(hKc.image hf).isClosed, ho _ hK.isOpen⟩
  have hall := isPreconnected_univ.subset_isClopen hh ⟨f p, mem_univ _, p, hpK, rfl⟩
  obtain ⟨z,hz,he⟩ := hall (mem_univ c)
  exact hLU (hsub hz) he

theorem OMA.solution : type_of% @OMA.S_mo_191594.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ _ _ H
  let Q := Quotient (MulAction.orbitRel G X)
  let q : X → Q := Quotient.mk _
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro x
  let C := connectedComponent x
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  let A := q ⁻¹' C
  have hA : IsClosed A := isClosed_connectedComponent.preimage hq.continuous
  obtain ⟨a,ha⟩ := hq.surjective x
  have haA : a ∈ A := by change q a ∈ connectedComponent x; rw [ha]; exact mem_connectedComponent
  obtain ⟨U,hU,⟨p,hp⟩,ht⟩ := H A hA ⟨a,haA⟩
  let B := U ∩ A
  let i : B → A := fun b => ⟨b,b.2.2⟩
  have hi : IsOpenEmbedding i := by
    refine ⟨?_, ?_⟩
    · apply IsEmbedding.of_comp (f := i) (g := Subtype.val) (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      exact IsEmbedding.subtypeVal
    · have he : range i = Subtype.val ⁻¹' U := by
        ext b
        constructor
        · rintro ⟨z,rfl⟩
          exact z.2.1
        · intro h
          exact ⟨⟨b, h,b.2⟩,Subtype.ext rfl⟩
      rw [he]
      exact hU.preimage continuous_subtype_val
  letI : LocallyCompactSpace A := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : LocallyCompactSpace B := hi.locallyCompactSpace
  letI : T2Space B := ht
  let f := C.restrictPreimage q ∘ i
  have hf : Continuous f := hq.continuous.restrictPreimage.comp hi.continuous
  have ho : IsOpenMap f := (hq.isOpenMap.restrictPreimage C).comp hi.isOpenMap
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr mem_connectedComponent)
  intro y hy
  have h1 := patch f hf ho ⟨p,hp⟩ (⟨x,mem_connectedComponent⟩ : C)
  have h2 := patch f hf ho ⟨p,hp⟩ (⟨y,hy⟩ : C)
  exact congrArg Subtype.val (h2.symm.trans h1)
