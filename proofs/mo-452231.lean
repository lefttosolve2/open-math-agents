import OMAStatements.S_mo_452231

open CategoryTheory Limits Opposite OMA.S_mo_452231

theorem OMA.solution : type_of% @OMA.S_mo_452231.main := by
  intro C _
  have build {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ C)
      (h : ∀ X, ∃ j, Nonempty (X ⟶ F.obj j)) :
      ∃ P : Cᵒᵖ ⥤ Type, IsIndObject P ∧ HasFullSupport P := by
    refine ⟨colimit (F ⋙ yoneda), IsIndObject.mk (IndObjectPresentation.ofCocone (colimit.cocone (F ⋙ yoneda)) (colimit.isColimit _)), ?_⟩
    intro X
    obtain ⟨j, ⟨f⟩⟩ := h X
    exact ⟨(colimit.ι (F ⋙ yoneda) j).app (op X) f⟩
  refine ⟨fun _ => build (𝟭 C) (fun X => ⟨X, ⟨𝟙 X⟩⟩), ?_, ?_⟩
  · rintro ⟨P, hP, hfull⟩ X Y
    have := hP.isFiltered
    let a (X : C) : CostructuredArrow yoneda P := CostructuredArrow.mk (yonedaEquiv.symm (hfull X).some)
    exact ⟨(IsFiltered.max (a X) (a Y)).left, ⟨(IsFiltered.leftToMax (a X) (a Y)).left⟩,
      ⟨(IsFiltered.rightToMax (a X) (a Y)).left⟩⟩
  · rintro hdir ⟨A, hA⟩
    choose Z hZ1 hZ2 using hdir
    let B : ℕ → C := Nat.rec (A 0) (fun k b => Z b (A (k + 1)))
    let f : ∀ n, B n ⟶ B (n + 1) := fun n => (hZ1 (B n) (A (n + 1))).some
    let g : ∀ n, A n ⟶ B n := fun n =>
      match n with
      | 0 => 𝟙 (A 0)
      | k + 1 => (hZ2 (B k) (A (k + 1))).some
    apply build (Functor.ofSequence f)
    intro X
    obtain ⟨n, ⟨h⟩⟩ := hA X
    exact ⟨n, ⟨h ≫ g n⟩⟩
