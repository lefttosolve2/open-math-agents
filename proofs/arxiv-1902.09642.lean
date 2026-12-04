import OMAStatements.S_arxiv_1902_09642

namespace OMA.X_arxiv_1902_09642
open OMA.S_arxiv_1902_09642 Set

lemma julia_closed (R : Sphere → Sphere) : IsClosed (julia R) := by
  unfold julia
  rw [isClosed_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨U, hU, hzU, hE⟩
  exact ⟨U, fun w hw => ⟨U, hU, hw, hE⟩, hU, hzU⟩

lemma inv1 (g : Rotation) (z : Sphere) : g.val.1 (g.val.2 z) = z := by
  obtain ⟨_, r, hr⟩ := g
  subst hr
  simp [evaluation]

lemma inv2 (g : Rotation) (z : Sphere) : g.val.2 (g.val.1 z) = z := by
  obtain ⟨_, r, hr⟩ := g
  subst hr
  simp [evaluation]

end OMA.X_arxiv_1902_09642

open OMA.S_arxiv_1902_09642 OMA.X_arxiv_1902_09642 Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  have hJ := julia_closed R
  have e : symmetries R = ⋂ z ∈ julia R,
      ((fun g : Rotation => g.val.1 z) ⁻¹' julia R ∩ (fun g : Rotation => g.val.2 z) ⁻¹' julia R) := by
    ext g
    simp only [symmetries, mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]
    constructor
    · intro h z hz
      refine ⟨h ▸ mem_image_of_mem _ hz, ?_⟩
      rw [← h] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [inv2]; exact hw
    · intro h
      apply Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩; exact (h w hw).1
      · intro z hz
        exact ⟨g.val.2 z, (h z hz).2, inv1 g z⟩
  rw [e]
  refine isClosed_biInter fun z _ => (hJ.preimage ?_).inter (hJ.preimage ?_)
  · exact (continuous_apply z).comp (continuous_fst.comp continuous_subtype_val)
  · exact (continuous_apply z).comp (continuous_snd.comp continuous_subtype_val)
