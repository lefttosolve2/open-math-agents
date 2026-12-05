import OMAStatements.S_mo_364779

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    letI : TopologicalSpace S := T
    apply (hT f).2
    apply continuous_def.2
    intro U hU
    exact hf U (fun g hg => hU.preimage ((hT g).1 hg))
  · intro hF
    let T : TopologicalSpace S :=
      { IsOpen := fun U => ∀ g ∈ F, IsOpen (g ⁻¹' U)
        isOpen_univ := fun g _ => isOpen_univ
        isOpen_inter := fun _ _ hU hV g hg => (hU g hg).inter (hV g hg)
        isOpen_sUnion := by
          intro s hs g hg
          rw [Set.preimage_sUnion]
          exact isOpen_iUnion fun U => isOpen_iUnion fun hU => hs U hU g hg }
    letI : TopologicalSpace S := T
    refine ⟨T, fun f => ⟨?_, ?_⟩⟩
    · intro hf
      exact continuous_def.2 fun _ hU => hU f hf
    · intro hf
      exact hF f fun U hU => (continuous_def.1 hf) U hU
