import OMAStatements.S_arxiv_1902_09642
import Mathlib

open OMA.S_arxiv_1902_09642

private lemma closedJ (R : Sphere → Sphere) : IsClosed (julia R) := by
  apply IsOpen.isClosed_compl
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨U, hU, hz, he⟩
  exact ⟨U, fun y hy => ⟨U, hU, hy, he⟩, hU, hz⟩

private lemma charSym (R : Sphere → Sphere) (g : Rotation) :
    g ∈ symmetries R ↔ ∀ z ∈ julia R, g.val.1 z ∈ julia R ∧ g.val.2 z ∈ julia R := by
  obtain ⟨_, m, rfl⟩ := g
  change ((fun z : Sphere => m.val • z) '' julia R = julia R) ↔ _
  constructor
  · intro h z hz
    constructor
    · exact h ▸ Set.mem_image_of_mem (fun x : Sphere => m.val • x) hz
    · obtain ⟨x, hx, he⟩ := h.symm ▸ hz
      change m.val⁻¹ • z ∈ julia R
      subst z
      simpa using hx
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact (h z hz).1
    · intro z hz
      exact ⟨m.val⁻¹ • z, (h z hz).2, smul_inv_smul _ _⟩

 theorem OMA.solution : type_of% @OMA.S_arxiv_1902_09642.main := by
  intro R _
  have eqn : symmetries R = ⋂ z : julia R, {g : Rotation | g.val.1 z ∈ julia R ∧ g.val.2 z ∈ julia R} := by
    ext g
    simp only [charSym, Set.mem_iInter, Set.mem_setOf_eq, Subtype.forall]
  rw [eqn]
  apply isClosed_iInter
  intro z
  have h₁ : Continuous (fun g : Rotation => g.val.1 z) := (continuous_apply z.val).comp (continuous_fst.comp continuous_subtype_val)
  have h₂ : Continuous (fun g : Rotation => g.val.2 z) := (continuous_apply z.val).comp (continuous_snd.comp continuous_subtype_val)
  exact ((closedJ R).preimage h₁).inter ((closedJ R).preimage h₂)
