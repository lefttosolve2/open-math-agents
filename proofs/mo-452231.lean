import OMAStatements.S_mo_452231

-- Problem: Ind-objects with "full support"
-- Upstream: formal-conjectures statements/mo-452231.lean:0 (declaration OMA.S_mo_452231.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_452231 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_452231.main := by
  intro C _
  have gen : ∀ (I : Type) [SmallCategory I] [CategoryTheory.IsFiltered I] (F : I ⥤ C),
      (∀ X : C, ∃ i, Nonempty (X ⟶ F.obj i)) →
      ∃ P : Cᵒᵖ ⥤ Type, CategoryTheory.Limits.IsIndObject P ∧ HasFullSupport P := by
    intro I _ _ F hF
    refine ⟨CategoryTheory.Limits.colimit (F ⋙ CategoryTheory.yoneda),
      CategoryTheory.Limits.IsIndObject.mk
        (CategoryTheory.Limits.IndObjectPresentation.ofCocone
          (CategoryTheory.Limits.colimit.cocone _) (CategoryTheory.Limits.colimit.isColimit _)),
      ?_⟩
    intro X
    obtain ⟨i, ⟨g⟩⟩ := hF X
    exact ⟨(CategoryTheory.Limits.colimit.ι (F ⋙ CategoryTheory.yoneda) i).app
      (Opposite.op X) g⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hC
    exact gen C (CategoryTheory.Functor.id C) (fun X => ⟨X, ⟨CategoryTheory.CategoryStruct.id X⟩⟩)
  · rintro ⟨P, ⟨⟨Pr⟩⟩, hP⟩ X Y
    have hsurj : ∀ Z : C, ∃ i, Nonempty (Z ⟶ Pr.F.obj i) := by
      intro Z
      obtain ⟨x⟩ := hP Z
      have hc := CategoryTheory.Limits.isColimitOfPreserves
        ((CategoryTheory.evaluation Cᵒᵖ Type).obj (Opposite.op Z)) Pr.coconeIsColimit
      obtain ⟨i, y, -⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit hc x
      exact ⟨i, ⟨y⟩⟩
    obtain ⟨i, ⟨gi⟩⟩ := hsurj X
    obtain ⟨j, ⟨gj⟩⟩ := hsurj Y
    refine ⟨Pr.F.obj (CategoryTheory.IsFiltered.max i j),
      ⟨gi ≫ Pr.F.map (CategoryTheory.IsFiltered.leftToMax i j)⟩,
      ⟨gj ≫ Pr.F.map (CategoryTheory.IsFiltered.rightToMax i j)⟩⟩
  · rintro hD ⟨A, hA⟩
    choose D hD1 hD2 using hD
    let B : ℕ → C := fun n => Nat.rec (A 0) (fun k Bk => D Bk (A (k + 1))) n
    let f : ∀ n, B n ⟶ B (n + 1) := fun n => (hD1 (B n) (A (n + 1))).some
    have g : ∀ n, Nonempty (A n ⟶ B n) := by
      intro n
      cases n with
      | zero => exact ⟨CategoryTheory.CategoryStruct.id _⟩
      | succ k => exact hD2 (B k) (A (k + 1))
    refine gen ℕ (CategoryTheory.Functor.ofSequence f) ?_
    intro X
    obtain ⟨n, ⟨h⟩⟩ := hA X
    exact ⟨n, ⟨h ≫ (g n).some⟩⟩


