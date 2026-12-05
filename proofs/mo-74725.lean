import OMAStatements.S_mo_74725

-- Problem: Fibres of a morphism and residue field
-- Upstream: formal-conjectures statements/mo-74725.lean:0 (declaration OMA.S_mo_74725.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_74725 in
theorem OMA.solution : type_of% @OMA.S_mo_74725.main := by
  intro X S f s x
  have hs : Function.Surjective ((f.fiberι s).residueFieldMap x) := by
    have h1 := (f.fiberι s).stalkMap_surjective x
    intro y
    obtain ⟨z, rfl⟩ := (f.fiber s).residue_surjective x y
    obtain ⟨w, rfl⟩ := h1 z
    refine ⟨X.residue _ w, ?_⟩
    rw [← CommRingCat.comp_apply, AlgebraicGeometry.Scheme.residue_residueFieldMap, CommRingCat.comp_apply]
  rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]
  exact ⟨((f.fiberι s).residueFieldMap x).hom.injective, hs⟩


