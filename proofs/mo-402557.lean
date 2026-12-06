import OMAStatements.S_mo_402557

open CategoryTheory FirstOrder FirstOrder.Language OMA.S_mo_402557

theorem OMA.solution : type_of% @OMA.S_mo_402557.main := by
  intro σ τ S T C D F
  constructor
  · rintro ⟨Γ, hΓ⟩ U M hEq
    have hM_mem : M ∈ {N : Models T D | (N.model : Type _) ⊨ Γ} := by
      change (M.model : Type _) ⊨ Γ
      rw [Theory.model_iff]
      intro φ hφ
      have hU : (Filter.Product (U : Filter (Models S C))
          (fun A => ((F.obj A).model : Type _))) ⊨ φ := by
        rw [Ultraproduct.sentence_realize]
        refine Filter.Eventually.of_forall fun A => ?_
        have hFA : ((F.obj A).model : Type _) ⊨ Γ := by
          have hmem : F.obj A ∈ {N : Models T D | (N.model : Type _) ⊨ Γ} := by
            rw [← hΓ]
            exact Set.mem_range_self A
          exact hmem
        rw [Theory.model_iff] at hFA
        exact hFA φ hφ
      exact (elementarilyEquivalent_iff.mp hEq φ).mp hU
    rw [hΓ]
    exact hM_mem
  · intro hU
    let Γ : τ.Theory := {φ : τ.Sentence | ∀ A : Models S C, ((F.obj A).model : Type _) ⊨ φ}
    refine ⟨Γ, ?_⟩
    ext M
    constructor
    · rintro ⟨A, rfl⟩
      change ((F.obj A).model : Type _) ⊨ Γ
      rw [Theory.model_iff]
      intro φ hφ
      exact hφ A
    · intro hM
      change (M.model : Type _) ⊨ Γ at hM
      rw [Theory.model_iff] at hM
      let B : Set (Set (Models S C)) :=
        {s | ∃ φ : τ.Sentence, (M.model : Type _) ⊨ φ ∧
          s = {A : Models S C | ((F.obj A).model : Type _) ⊨ φ}}
      have hne : (Filter.generate B).NeBot := by
        rw [Filter.generate_neBot_iff]
        intro t ht hfin
        have hrepr : ∃ φ : τ.Sentence, (M.model : Type _) ⊨ φ ∧
            {A : Models S C | ((F.obj A).model : Type _) ⊨ φ} = ⋂₀ t := by
          revert ht
          refine Set.Finite.induction_on t hfin ?_ ?_
          · intro _
            refine ⟨(⊥ : τ.Sentence).not, ?_, ?_⟩
            · simp [Sentence.Realize]
            · ext A
              simp [Sentence.Realize]
          · intro s t hs htfin ih ht
            have hsB : s ∈ B := ht (Set.mem_insert s t)
            have htB : t ⊆ B := fun x hx => ht (Set.mem_insert_of_mem s hx)
            obtain ⟨φ₁, hM₁, hEq₁⟩ := ih htB
            obtain ⟨φ₂, hM₂, hEq₂⟩ := hsB
            refine ⟨φ₂ ⊓ φ₁, ?_, ?_⟩
            · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf]
              exact ⟨hM₂, hM₁⟩
            · ext A
              simp only [Set.mem_setOf_eq, Set.sInter_insert, Set.mem_inter_iff]
              rw [← hEq₁, hEq₂]
              simp [Sentence.Realize]
        obtain ⟨φ, hMφ, hEq⟩ := hrepr
        rw [← hEq]
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hnot_mem : φ.not ∈ Γ := by
          intro A
          have hA : ¬ (((F.obj A).model : Type _) ⊨ φ) := by
            intro h
            have hmem : A ∈ ({A : Models S C | ((F.obj A).model : Type _) ⊨ φ} : Set _) := h
            rw [hempty] at hmem
            exact hmem
          simpa [Sentence.Realize] using hA
        have hMnot : (M.model : Type _) ⊨ φ.not := hM φ.not hnot_mem
        have : ¬ ((M.model : Type _) ⊨ φ) := by
          simpa [Sentence.Realize] using hMnot
        exact this hMφ
      obtain ⟨U, hUle⟩ := Ultrafilter.exists_le (Filter.generate B)
      have hreal : ∀ φ : τ.Sentence, (M.model : Type _) ⊨ φ →
          (Filter.Product (U : Filter (Models S C))
            (fun A => ((F.obj A).model : Type _))) ⊨ φ := by
        intro φ hMφ
        rw [Ultraproduct.sentence_realize]
        have hmemB : {A : Models S C | ((F.obj A).model : Type _) ⊨ φ} ∈ B :=
          ⟨φ, hMφ, rfl⟩
        exact hUle (Filter.mem_generate_of_mem hmemB)
      have hEq : (Filter.Product (U : Filter (Models S C))
          (fun A => ((F.obj A).model : Type _))) ≅[τ] (M.model : Type _) := by
        rw [elementarilyEquivalent_iff]
        intro φ
        constructor
        · intro hP
          by_contra hMφ
          have hMnot : (M.model : Type _) ⊨ φ.not := by
            simpa [Sentence.Realize] using hMφ
          have hPnot := hreal φ.not hMnot
          have : ¬ ((Filter.Product (U : Filter (Models S C))
              (fun A => ((F.obj A).model : Type _))) ⊨ φ) := by
            simpa [Sentence.Realize] using hPnot
          exact this hP
        · exact hreal φ
      exact hU U M hEq
