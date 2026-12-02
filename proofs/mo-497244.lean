import OMAStatements.S_mo_497244

namespace OMA.P_mo_497244

open OMA.S_mo_497244 CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

noncomputable def fiberLimitIso {I : Type u₁} {J : Type u₂} {C : Type u₃}
    [Category.{v₁} I] [Category.{v₂} J] [Category.{v₃} C]
    (π : J ⥤ I) [π.IsFibered] (F : J ⥤ C)
    [HasLimit F] [∀ i : I, HasLimit (Fiber.fiberInclusion (p := π) (S := i) ⋙ F)]
    [HasLimit (fiberLimitFunctor π F)] :
    limit F ≅ limit (fiberLimitFunctor π F) where
  hom := limit.lift (fiberLimitFunctor π F)
    { pt := limit F
      π :=
        { app := fun i => limit.lift (Fiber.fiberInclusion (p := π) (S := i) ⋙ F)
            { pt := limit F
              π :=
                { app := fun y => limit.π F y.1
                  naturality := fun y₁ y₂ g => by
                    simp only [Functor.const_obj_map]
                    erw [Category.id_comp]
                    exact (limit.w F (Fiber.fiberInclusion.map g)).symm } }
          naturality := fun {i' i} u => limit.hom_ext fun y => by
            simp only [Functor.const_obj_map]
            erw [Category.id_comp, Category.assoc, limit.lift_π]
            dsimp [fiberLimitFunctor]
            erw [limit.lift_π]
            dsimp
            erw [← Category.assoc, limit.lift_π]
            exact (limit.w F (IsPreFibered.pullbackMap y.2 u)).symm } }
  inv := limit.lift F
    { pt := limit (fiberLimitFunctor π F)
      π :=
        { app := fun j =>
            limit.π (fiberLimitFunctor π F) (π.obj j) ≫
              limit.π (Fiber.fiberInclusion (p := π) (S := π.obj j) ⋙ F) (Fiber.mk rfl)
          naturality := fun {a b} f => by
            simp only [Functor.const_obj_map]
            let y : Fiber π (π.obj b) := Fiber.mk rfl
            let y' : Fiber π (π.obj a) := Fiber.mk (IsPreFibered.pullbackObj_proj y.2 (π.map f))
            let pb : y'.1 ⟶ b := IsPreFibered.pullbackMap y.2 (π.map f)
            have hc : IsCartesian π (π.map f) pb := IsPreFibered.pullbackMap.IsCartesian y.2 (π.map f)
            have hf : IsHomLift π (π.map f) f := inferInstance
            let χ := @IsCartesian.map _ _ _ _ π _ _ _ _ (π.map f) pb hc a f hf
            have hw1 := limit.w (Fiber.fiberInclusion (p := π) (S := π.obj a) ⋙ F)
              (⟨χ, @IsCartesian.map_isHomLift _ _ _ _ π _ _ _ _ (π.map f) pb hc a f hf⟩ :
                (Fiber.mk rfl : Fiber π (π.obj a)) ⟶ y')
            have hfac : χ ≫ pb = f :=
              @IsCartesian.fac _ _ _ _ π _ _ _ _ (π.map f) pb hc a f hf
            have hw2 : limit.π (fiberLimitFunctor π F) (π.obj a) ≫
                (fiberLimitFunctor π F).map (π.map f) =
                limit.π (fiberLimitFunctor π F) (π.obj b) :=
              limit.w (fiberLimitFunctor π F) (π.map f)
            have hsub : (fiberLimitFunctor π F).map (π.map f) ≫
                limit.π (Fiber.fiberInclusion (p := π) (S := π.obj b) ⋙ F) (Fiber.mk rfl) =
                limit.π (Fiber.fiberInclusion (p := π) (S := π.obj a) ⋙ F) (Fiber.mk rfl) ≫ F.map f := by
              dsimp [fiberLimitFunctor]
              erw [limit.lift_π]
              change limit.π (Fiber.fiberInclusion (p := π) (S := π.obj a) ⋙ F) y' ≫ F.map pb =
                limit.π (Fiber.fiberInclusion (p := π) (S := π.obj a) ⋙ F) (Fiber.mk rfl) ≫ F.map f
              rw [← hfac]; erw [F.map_comp, ← Category.assoc]
              exact congrArg (· ≫ F.map pb)
                (show limit.π (Fiber.fiberInclusion (p := π) (S := π.obj a) ⋙ F) y' =
                  limit.π (Fiber.fiberInclusion (p := π) (S := π.obj a) ⋙ F) (Fiber.mk rfl) ≫
                    F.map χ from hw1.symm)
            erw [Category.id_comp, ← hw2, Category.assoc, hsub, ← Category.assoc]
            rfl } }
  hom_inv_id := limit.hom_ext fun j => by
    simp only [Category.id_comp]
    erw [Category.assoc, limit.lift_π]
    dsimp
    erw [← Category.assoc, limit.lift_π]
    dsimp
    erw [limit.lift_π]
    rfl
  inv_hom_id := limit.hom_ext fun i => limit.hom_ext fun y => by
    rcases y with ⟨a, rfl⟩
    simp only [Category.id_comp]
    change (_ ≫ _) ≫ limit.π (Fiber.fiberInclusion (p := π) (S := π.obj a) ⋙ F) (Fiber.mk rfl) =
      limit.π (fiberLimitFunctor π F) (π.obj a) ≫
        limit.π (Fiber.fiberInclusion (p := π) (S := π.obj a) ⋙ F) (Fiber.mk rfl)
    conv_lhs => arg 1; erw [Category.assoc, limit.lift_π]
    dsimp
    erw [Category.assoc, limit.lift_π]
    dsimp
    erw [limit.lift_π]
    rfl

end OMA.P_mo_497244

theorem OMA.solution : type_of% @OMA.S_mo_497244.main :=
  fun π _ F _ _ _ => ⟨OMA.P_mo_497244.fiberLimitIso π F⟩
