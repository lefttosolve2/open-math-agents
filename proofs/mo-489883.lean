import OMAStatements.S_mo_489883

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_489883.main := by
  intro C _ _ ι M _ _
  let f : ι → C := fun _ => M
  let P := ∏ᶜ f
  let S := ∐ f
  let rows : (P ⟶ P) ≃+ (ι → (P ⟶ M)) :=
    { toFun := fun a i => a ≫ Pi.π f i
      invFun := fun a => Pi.lift (f := f) a
      left_inv := fun a => Pi.hom_ext _ _ (fun i => Pi.lift_π _ _)
      right_inv := fun a => funext (fun i => Pi.lift_π _ _)
      map_add' := fun a b => funext (fun i => by simp) }
  let cols : (S ⟶ S) ≃+ (ι → (M ⟶ S)) :=
    { toFun := fun a i => Sigma.ι f i ≫ a
      invFun := fun a => Sigma.desc (f := f) a
      left_inv := fun a => Sigma.hom_ext _ _ (fun i => Sigma.ι_desc _ _)
      right_inv := fun a => funext (fun i => Sigma.ι_desc _ _)
      map_add' := fun a b => funext (fun i => by simp) }
  refine ⟨rows, cols, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro a b i
    change (a ≫ b) ≫ Pi.π f i = rows.symm (rows a) ≫ (b ≫ Pi.π f i)
    rw [rows.symm_apply_apply, Category.assoc]
  · intro a b i
    change Sigma.ι f i ≫ (a ≫ b) = (Sigma.ι f i ≫ a) ≫ cols.symm (cols b)
    rw [cols.symm_apply_apply, Category.assoc]
