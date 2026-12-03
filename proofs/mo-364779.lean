import OMAStatements.S_mo_364779

-- Problem: Going from a class of path functions to a topology
-- Upstream: formal-conjectures statements/mo-364779.lean:0 (declaration OMA.S_mo_364779.main)
-- Credit: @SecretMNC (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- Final-topology characterization: a class `F` of maps `ℝ → S` is exactly the
continuous maps for some topology on `S` iff `F` contains every map that pulls back
every `F`-open set to an open set. The witnessing topology is the final topology
induced by the maps of `F`. -/
theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    have hcont : @Continuous ℝ S inferInstance T f := by
      rw [continuous_def]
      intro U hU
      exact hf U (fun g hg => ((hT g).mp hg).isOpen_preimage U hU)
    exact (hT f).mpr hcont
  · intro h
    let isOp : Set S → Prop := fun U => ∀ g ∈ F, IsOpen (g ⁻¹' U)
    refine ⟨⟨isOp, ?_, ?_, ?_⟩, ?_⟩
    · intro _ _
      exact isOpen_univ
    · intro U V hU hV g hg
      exact (hU g hg).inter (hV g hg)
    · intro U hU g hg
      rw [Set.preimage_sUnion]
      refine isOpen_iUnion (fun t => isOpen_iUnion (fun ht => ?_))
      exact hU t ht g hg
    · intro f
      constructor
      · intro hf
        rw [continuous_def]
        intro U hU
        exact hU f hf
      · intro hcont
        exact h f (fun U hU => (continuous_def.mp hcont) U hU)
