import OMAStatements.S_mo_321453

namespace ZetaAux

open Bundle

/-- Joint continuity of a coordinate change on `s × F`, for any set `s` of base points where
both trivializations are defined. -/
theorem cont_coordChange {B F E : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace E] {proj : E → B} (e₁ e₂ : Trivialization F proj) (s : Set B)
    (hs : s ⊆ e₁.baseSet ∩ e₂.baseSet) :
    Continuous fun p : s × F => e₁.coordChange e₂ p.1.1 p.2 := by
  have h1 : Continuous fun p : s × F => ((p.1 : B), p.2) := by fun_prop
  have hsymm : Continuous fun p : s × F => e₁.toOpenPartialHomeomorph.symm ((p.1 : B), p.2) := by
    refine e₁.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous h1 ?_
    intro p
    rw [e₁.target_eq]
    exact ⟨(hs p.1.2).1, Set.mem_univ _⟩
  have h2 : Continuous fun p : s × F => e₂ (e₁.toOpenPartialHomeomorph.symm ((p.1 : B), p.2)) := by
    refine e₂.toOpenPartialHomeomorph.continuousOn.comp_continuous hsymm ?_
    intro p
    rw [e₂.mem_source, e₁.proj_symm_apply' (hs p.1.2).1]
    exact (hs p.1.2).2
  exact continuous_snd.comp h2

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_321453.main := by
  refine ⟨?_, ?_⟩
  · intro B F E _ _ _ proj _ ei ej
    apply ContinuousMap.continuous_of_continuous_uncurry
    have := ZetaAux.cont_coordChange ej ei (ei.baseSet ∩ ej.baseSet) (fun x hx => ⟨hx.2, hx.1⟩)
    convert this using 1
    funext p
    rfl
  · intro B F E _ _ _ proj _ ei ej ek
    apply ContinuousMap.continuous_of_continuous_uncurry
    have := ZetaAux.cont_coordChange ei ek (ei.baseSet ∩ ej.baseSet ∩ ek.baseSet)
      (fun x hx => ⟨hx.1.1, hx.2⟩)
    convert this using 1
    funext p
    simp only [Function.uncurry, OMA.S_mo_321453.toCO, OMA.S_mo_321453.transition]
    simp [Bundle.Trivialization.coordChangeHomeomorph_coe]
    rw [Bundle.Trivialization.coordChange_coordChange]
    · exact p.1.2.1.1
    · exact p.1.2.1.2
