import OMAStatements.S_mo_264146
import Mathlib.Tactic
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_264146.main := by
  classical
  intro X _ _ _ _ e x hx hne
  obtain ⟨L,R,hL,hR,hxL,hyR,sep⟩ := t2_separation hne
  obtain ⟨U,hU,hxU,sub⟩ := compact_exists_isClopen_in_isOpen
    (hL.inter (e.isOpen_inter_preimage hR)) (show x ∈ L ∩ (e.source ∩ e ⁻¹' R) from ⟨hxL,hx,hyR⟩)
  have hUs : U ⊆ e.source := fun z hz => (sub hz).2.1
  let V : Set X := e '' U
  have hVs : V ⊆ e.target := by rintro _ ⟨z,hz,rfl⟩; exact e.map_source (hUs hz)
  have hV : IsClopen V := ⟨(hU.isClosed.isCompact.image_of_continuousOn
    (e.continuousOn.mono hUs)).isClosed, e.isOpen_image_of_subset_source hU.isOpen hUs⟩
  have exc {z} (h : z ∈ V) : z ∉ U := by
    obtain ⟨a,ha,rfl⟩ := h
    intro h'
    exact Set.disjoint_left.1 sep (sub h').1 (sub ha).2.2
  let f : X → X := fun z => if z ∈ U then e z else if z ∈ V then e.symm z else z
  have eU : EqOn f e U := fun z hz => by simp [f,hz]
  have eV : EqOn f e.symm V := fun z hz => by simp [f,hz,exc hz]
  have eO : EqOn f id (U ∪ V)ᶜ := by
    intro z hz
    have h : z ∉ U ∧ z ∉ V := by simpa using hz
    simp [f,h.1,h.2]
  have hi : Function.Involutive f := by
    intro z
    by_cases hu : z ∈ U
    · rw [eU hu, eV (mem_image_of_mem e hu), e.left_inv (hUs hu)]
    by_cases hv : z ∈ V
    · obtain ⟨a,ha,rfl⟩ := hv
      rw [eV (mem_image_of_mem e ha), e.left_inv (hUs ha), eU ha]
    · simp [f,hu,hv]
  have hc : Continuous f := by
    apply continuousOn_univ.mp
    rw [← union_compl_self (U ∪ V), continuousOn_union_iff_of_isOpen
      (hU.isOpen.union hV.isOpen) (hU.union hV).compl.isOpen]
    exact ⟨(continuousOn_union_iff_of_isOpen hU.isOpen hV.isOpen).2
      ⟨(e.continuousOn.mono hUs).congr eU, (e.symm.continuousOn.mono hVs).congr eV⟩,
      continuousOn_id.congr eO⟩
  exact ⟨⟨⟨f,f,hi,hi⟩,hc,hc⟩,U,hU,hxU,hUs,eU,hi⟩
