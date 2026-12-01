import OMAStatements.S_mo_476317
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_476317.main := by
  intro C _ _ _ _ _ U D X _ i _
  let _ := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  let d : 𝟙_ C ⟶ D := (η_ U D) ≫ (i ▷ D) ≫ (λ_ D).hom
  let h := (λ_ X).inv ≫ (d ▷ X)
  change ∃ e : (kernel d ⊗ X) ≅ kernel h,
    e.hom ≫ kernel.ι h = (kernel.ι d ▷ X) ≫ (λ_ X).hom
  let e₁ := PreservesKernel.iso (tensorRight X) d
  let w : (d ▷ X) ≫ (Iso.refl (D ⊗ X)).hom = (λ_ X).hom ≫ h := by simp [h]
  let e₂ := kernel.mapIso (d ▷ X) h (λ_ X) (Iso.refl _) w
  have he₁ : e₁.hom ≫ kernel.ι ((tensorRight X).map d) = (tensorRight X).map (kernel.ι d) := by
    dsimp only [e₁]
    rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have he₂ : e₂.hom ≫ kernel.ι h = kernel.ι (d ▷ X) ≫ (λ_ X).hom := by
    dsimp only [e₂]
    rw [kernel.mapIso_hom]
    exact kernel.lift_ι _ _ _
  refine ⟨e₁ ≪≫ e₂, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he₂, ← Category.assoc]
  exact congrArg (fun k => k ≫ (λ_ X).hom) he₁
