import OMAStatements.S_mo_450121
open OMA.S_mo_450121
open Set

universe u

lemma mo450121_directedCoverCompact_iff_isCompact (X : Type u) [TopologicalSpace X] :
    DirectedCoverCompact X (@IsOpen X _) ↔ IsCompact (univ : Set X) := by
  classical
  constructor
  · intro h
    apply isCompact_of_finite_subcover
    intro ι U hU hcover
    let V : Finset ι → Set X := fun s => ⋃ i ∈ s, U i
    have hOpen : ∀ s, IsOpen (V s) :=
      fun s => isOpen_biUnion fun i _ => hU i
    have hDirected : Directed (· ⊆ ·) V :=
      directed_of_isDirected_le fun _ _ hst => biUnion_subset_biUnion_left hst
    have hUnion : (⋃ s, V s) = (univ : Set X) := by
      calc
        (⋃ s, V s) = ⋃ i, U i := (iUnion_eq_iUnion_finset U).symm
        _ = univ := eq_univ_of_forall fun x => hcover (mem_univ x)
    obtain ⟨s, hs⟩ := h (Finset ι) V hOpen hDirected hUnion
    refine ⟨s, ?_⟩
    change univ ⊆ V s
    exact le_of_eq hs.symm
  · intro h ι hι U hOpen hDirected hUnion
    obtain ⟨i, hi⟩ := h.elim_directed_cover U hOpen (le_of_eq hUnion.symm) hDirected
    exact ⟨i, eq_univ_of_forall fun x => hi (mem_univ x)⟩

theorem OMA.solution : type_of% @OMA.S_mo_450121.main := by
  refine ⟨?_, fun X t => @mo450121_directedCoverCompact_iff_isCompact X t⟩
  intro X
  letI t : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  calc
    DirectedCoverCompact X (fun _ => True) ↔ DirectedCoverCompact X (@IsOpen X t) := by
      constructor
      · intro h ι hι U _ hDirected hUnion
        exact h ι U (fun _ => trivial) hDirected hUnion
      · intro h ι hι U _ hDirected hUnion
        exact h ι U (fun i => isOpen_discrete (U i)) hDirected hUnion
    _ ↔ IsCompact (univ : Set X) := mo450121_directedCoverCompact_iff_isCompact X
    _ ↔ Finite X := isCompact_iff_finite.trans Set.finite_univ_iff
