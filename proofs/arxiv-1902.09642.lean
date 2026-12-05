import OMAStatements.S_arxiv_1902_09642

open OMA.S_arxiv_1902_09642

namespace OMA.P_arxiv_1902_09642
end OMA.P_arxiv_1902_09642

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  have hJ : IsClosed (julia R) := by
    unfold julia
    rw [isClosed_compl_iff, isOpen_iff_forall_mem_open]
    rintro z ⟨U, hU, hz, he⟩
    exact ⟨U, fun y hy => ⟨U, hU, hy, he⟩, hU, hz⟩
  have hset : symmetries R = (⋂ z ∈ julia R, {g : Rotation | g.val.1 z ∈ julia R}) ∩
      (⋂ z ∈ julia R, {g : Rotation | g.val.2 z ∈ julia R}) := by
    ext g
    rcases g with ⟨_, m, rfl⟩
    simp only [symmetries, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    show (fun z => m.val • z) '' julia R = julia R ↔
      (∀ z ∈ julia R, m.val • z ∈ julia R) ∧ (∀ z ∈ julia R, m.val⁻¹ • z ∈ julia R)
    constructor
    · intro h
      refine ⟨fun z hz => (Set.ext_iff.1 h _).1 (Set.mem_image_of_mem _ hz), fun z hz => ?_⟩
      obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.1 h z).2 hz
      rw [← hwz]
      simpa using hw
    · rintro ⟨h1, h2⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        exact h1 w hw
      · intro z hz
        exact ⟨m.val⁻¹ • z, h2 z hz, smul_inv_smul _ _⟩
  rw [hset]
  apply IsClosed.inter
  · exact isClosed_biInter fun z _ =>
      hJ.preimage ((continuous_apply z).comp (continuous_fst.comp continuous_subtype_val))
  · exact isClosed_biInter fun z _ =>
      hJ.preimage ((continuous_apply z).comp (continuous_snd.comp continuous_subtype_val))
