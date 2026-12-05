import OMAStatements.S_arxiv_1902_09642

-- Problem: Symmetries for Julia sets of rational maps
-- Upstream: formal-conjectures statements/arxiv-1902.09642.lean:0 (declaration OMA.S_arxiv_1902_09642.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace Arxiv1902_09642_Proof

open OMA.S_arxiv_1902_09642

private lemma isClosed_julia (R : Sphere → Sphere) : IsClosed (julia R) := by
  unfold julia
  rw [isClosed_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨U, hUopen, hzU, hUeq⟩
  exact ⟨U, fun w hw => ⟨U, hUopen, hw, hUeq⟩, hUopen, hzU⟩

private lemma symmetries_eq_inter (R : Sphere → Sphere) :
    symmetries R =
      (⋂ z ∈ julia R, {g : Rotation | g.val.1 z ∈ julia R}) ∩
      (⋂ z ∈ julia R, {g : Rotation | g.val.2 z ∈ julia R}) := by
  ext g
  rcases g.property with ⟨m, hm⟩
  have h1 : ∀ z : Sphere, g.val.1 z = m.val • z := fun z => by
    rw [← hm]; rfl
  have h2 : ∀ z : Sphere, g.val.2 z = m.val⁻¹ • z := fun z => by
    rw [← hm]; rfl
  simp only [symmetries, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · intro himg
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [← himg]
      exact ⟨z, hz, rfl⟩
    · rw [← himg] at hz
      rcases hz with ⟨w, hw, hwz⟩
      rw [h2, ← hwz, h1, inv_smul_smul]
      exact hw
  · rintro ⟨hfwd, hbwd⟩
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hfwd w hw
    · intro hz
      refine ⟨g.val.2 z, hbwd z hz, ?_⟩
      rw [h1, h2, smul_inv_smul]

end Arxiv1902_09642_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  rw [Arxiv1902_09642_Proof.symmetries_eq_inter]
  have hJ : IsClosed (OMA.S_arxiv_1902_09642.julia R) :=
    Arxiv1902_09642_Proof.isClosed_julia R
  apply IsClosed.inter
  · exact isClosed_biInter fun z _ =>
      hJ.preimage ((continuous_apply z).comp (continuous_fst.comp continuous_subtype_val))
  · exact isClosed_biInter fun z _ =>
      hJ.preimage ((continuous_apply z).comp (continuous_snd.comp continuous_subtype_val))
