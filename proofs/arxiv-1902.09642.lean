import OMAStatements.S_arxiv_1902_09642

-- Problem: arxiv-1902.09642 (statement written in this run, statements/arxiv-1902.09642.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_1902_09642

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  have hJulia : IsClosed (julia R) := by
    unfold julia
    apply IsOpen.isClosed_compl
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨U, hU, hz, hEq⟩
    exact Filter.mem_of_superset (hU.mem_nhds hz) fun w hw => ⟨U, hU, hw, hEq⟩
  let forward (z : julia R) (g : Rotation) : Sphere := g.val.1 z
  let backward (z : julia R) (g : Rotation) : Sphere := g.val.2 z
  have hForward (z : julia R) : Continuous (forward z) :=
    (continuous_apply z.val).comp (continuous_fst.comp continuous_subtype_val)
  have hBackward (z : julia R) : Continuous (backward z) :=
    (continuous_apply z.val).comp (continuous_snd.comp continuous_subtype_val)
  have hSet : symmetries R =
      (⋂ z : julia R, forward z ⁻¹' julia R) ∩
        (⋂ z : julia R, backward z ⁻¹' julia R) := by
    ext ⟨g, ⟨m, rfl⟩⟩
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    change ((fun z : Sphere => m.val • z) '' julia R = julia R) ↔
      (∀ z : julia R, m.val • (z : Sphere) ∈ julia R) ∧
      (∀ z : julia R, m.val⁻¹ • (z : Sphere) ∈ julia R)
    constructor
    · intro h
      constructor
      · intro z
        exact h.le ⟨z, z.property, rfl⟩
      · intro z
        have hz : (z : Sphere) ∈ (fun w : Sphere => m.val • w) '' julia R :=
          h.ge z.property
        obtain ⟨w, hw, hwz⟩ := hz
        rw [← hwz, inv_smul_smul]
        exact hw
    · rintro ⟨hf, hb⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        exact hf ⟨w, hw⟩
      · intro w hw
        exact ⟨m.val⁻¹ • w, hb ⟨w, hw⟩, smul_inv_smul _ _⟩
  rw [hSet]
  exact (isClosed_iInter fun z => hJulia.preimage (hForward z)).inter
    (isClosed_iInter fun z => hJulia.preimage (hBackward z))
