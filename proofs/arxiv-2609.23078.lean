import OMAStatements.S_arxiv_2609_23078

open OMA.S_arxiv_2609_23078 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main := by
  intro B I _ S h hh low reach
  classical
  let C : Set (Set B) := {A | Extremal S h A ∧ A ≠ univ}
  have hstep {A : Set B} (hA : Extremal S h A) {u v : B}
      (hedge : ∃ i b, u ∈ S i b ∧ u ≠ h i b ∧ v ∈ S i b) (hu : u ∈ A) : v ∈ A := by
    obtain ⟨i,b,huS,huh,hvS⟩ := hedge
    rcases hA i b with he|he|he
    · have : u ∈ (∅ : Set B) := he ▸ ⟨huS,hu⟩
      simpa using this
    · exact (show v ∈ S i b ∩ A from he.symm ▸ hvS).2
    · exact (huh (mem_singleton_iff.mp (he ▸ ⟨huS,hu⟩))).elim
  have hlow {A : Set B} (ha : A ∈ C) : low ∉ A := by
    intro hl
    apply ha.2
    apply eq_univ_of_forall
    intro x
    induction reach x with
    | refl => exact hl
    | tail _ he ih => exact hstep ha.1 he ih
  let U : Set B := ⋃₀ C
  have hU : U ∈ C := by
    refine ⟨?_, ?_⟩
    · intro i b
      by_cases he : ∃ u ∈ S i b ∩ U, u ≠ h i b
      · obtain ⟨u,⟨hu,huU⟩,hne⟩ := he
        obtain ⟨A,hA,huA⟩ := mem_sUnion.mp huU
        right
        left
        exact subset_antisymm inter_subset_left (fun v hv => ⟨hv,
          mem_sUnion.mpr ⟨A,hA,hstep hA.1 ⟨i,b,hu,hne,hv⟩ huA⟩⟩)
      · push_neg at he
        by_cases hm : h i b ∈ U
        · exact Or.inr (Or.inr (subset_antisymm
            (fun _ hu => mem_singleton_iff.mpr (he _ hu))
            (singleton_subset_iff.mpr ⟨hh i b,hm⟩)))
        · left
          exact eq_empty_iff_forall_notMem.mpr (fun u hu => hm (he u hu ▸ hu.2))
    · intro he
      have : low ∈ U := he ▸ mem_univ low
      obtain ⟨A,hA,ha⟩ := mem_sUnion.mp this
      exact hlow hA ha
  have hg : IsGreatest C U := ⟨hU,fun A hA => subset_sUnion_of_mem hA⟩
  exact ⟨U,hg,fun A hA => hA.unique hg⟩
