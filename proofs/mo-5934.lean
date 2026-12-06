import OMAStatements.S_mo_5934

open OMA.S_mo_5934

theorem OMA.solution : type_of% @OMA.S_mo_5934.main := by
  intro n S F
  have polar (T : Set (LinAut n)) (E : Set (Form n)) :
      T ⊆ stab E ↔ E ⊆ invForms T := by
    constructor
    · intro h f hf g hg
      exact h hg f hf
    · intro h g hg f hf
      exact h hf g hg
  have subsetDouble (T : Set (LinAut n)) : T ⊆ stab (invForms T) :=
    (polar T (invForms T)).2 (fun _ hf => hf)
  have formsDouble (E : Set (Form n)) : E ⊆ invForms (stab E) :=
    (polar (stab E) E).1 (fun _ hg => hg)
  have closureLe : Subgroup.closure S ≤ stab (invForms S) :=
    (Subgroup.closure_le (stab (invForms S))).2 (subsetDouble S)
  refine ⟨polar S F, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro f hf g hg
      exact hf g (Subgroup.subset_closure hg)
    · exact (polar (Subgroup.closure S) (invForms S)).1 closureLe
  · refine ⟨?_, ?_⟩
    · change invForms (stab (invForms S)) = invForms S
      apply Set.Subset.antisymm
      · intro f hf g hg
        exact hf g (subsetDouble S hg)
      · exact formsDouble (invForms S)
    · intro H hH
      change invForms (H : Set (LinAut n)) = invForms S at hH
      exact (polar H (invForms S)).2 (by rw [hH])
  · refine ⟨?_, ?_⟩
    · change stab (invForms (stab F)) = stab F
      apply le_antisymm
      · intro g hg f hf
        exact hg f (formsDouble F hf)
      · exact subsetDouble (stab F)
    · intro E hE
      change stab E = stab F at hE
      exact (polar (stab F) E).1 (by rw [hE])
