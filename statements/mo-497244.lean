import Mathlib

/-!
# Limits over Fibered Categories

Source: https://mathoverflow.net/questions/497244
Credit: @mcilwain

Let `π : J ⥤ I` be a Grothendieck fibration and `F : J ⥤ C` a diagram into `C` admitting the
relevant limits. Is `lim_J F` isomorphic to `lim_I (i ↦ lim_{J_i} F_i)`?
-/

namespace OMA.S_mo_497244

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

section
variable {I : Type u₁} {J : Type u₂} {C : Type u₃}
  [Category.{v₁} I] [Category.{v₂} J] [Category.{v₃} C]
  (π : J ⥤ I) [π.IsFibered] (F : J ⥤ C)
  [∀ i : I, HasLimit (Fiber.fiberInclusion (p := π) (S := i) ⋙ F)]

private noncomputable def pbObj {i' i : I} (u : i' ⟶ i) (y : Fiber π i) : Fiber π i' :=
  Fiber.mk (IsPreFibered.pullbackObj_proj y.2 u)

private noncomputable def pbMap {i' i : I} (u : i' ⟶ i) (y : Fiber π i) :
    Fiber.fiberInclusion.obj (pbObj π u y) ⟶ Fiber.fiberInclusion.obj y :=
  IsPreFibered.pullbackMap y.2 u

/-- Covariant functor `I ⥤ C` sending `i` to `lim_{J_i} F_i` via Cartesian pullback lifts. -/
noncomputable def fiberLimitFunctor : I ⥤ C where
  obj i := limit (Fiber.fiberInclusion (p := π) (S := i) ⋙ F)
  map {i' i} u := limit.lift (Fiber.fiberInclusion (p := π) (S := i) ⋙ F)
    { pt := limit (Fiber.fiberInclusion (p := π) (S := i') ⋙ F)
      π :=
        { app := fun y => limit.π _ (pbObj π u y) ≫ F.map (pbMap π u y)
          naturality := fun y₁ y₂ g => by
            let c₂ : IsCartesian π u (pbMap π u y₂) := IsPreFibered.pullbackMap.IsCartesian y₂.2 u
            let hcomp := @IsHomLift.comp _ _ _ _ π _ _ _ _ _ _ u (𝟙 i)
              (pbMap π u y₁) (Fiber.fiberInclusion.map g)
              (IsPreFibered.pullbackMap.IsCartesian y₁.2 u).toIsHomLift g.2
            let hl : IsHomLift π u (pbMap π u y₁ ≫ Fiber.fiberInclusion.map g) := by
              simpa only [Category.comp_id] using hcomp
            let χ := @IsCartesian.map _ _ _ _ π _ _ _ _ u (pbMap π u y₂) c₂ _
              (pbMap π u y₁ ≫ Fiber.fiberInclusion.map g) hl
            have hw := limit.w (Fiber.fiberInclusion (p := π) (S := i') ⋙ F)
              (⟨χ, @IsCartesian.map_isHomLift _ _ _ _ π _ _ _ _ u (pbMap π u y₂) c₂ _
                (pbMap π u y₁ ≫ Fiber.fiberInclusion.map g) hl⟩ : pbObj π u y₁ ⟶ pbObj π u y₂)
            simp only [Functor.const_obj_map, Functor.comp_map, Category.assoc]
            erw [Category.id_comp]
            rw [← F.map_comp, ← @IsCartesian.fac _ _ _ _ π _ _ _ _ u (pbMap π u y₂) c₂ _
              (pbMap π u y₁ ≫ Fiber.fiberInclusion.map g) hl, F.map_comp, ← Category.assoc]
            exact congrArg (· ≫ F.map (pbMap π u y₂)) hw.symm } }
  map_id i := limit.hom_ext fun y => by
    simp only [limit.lift_π, Category.id_comp]
    exact limit.w (Fiber.fiberInclusion (p := π) (S := i) ⋙ F)
      (⟨pbMap π (𝟙 i) y, (IsPreFibered.pullbackMap.IsCartesian (p := π) y.2 (𝟙 i)).toIsHomLift⟩ :
        pbObj π (𝟙 i) y ⟶ y)
  map_comp {i₁ i₂ i₃} u v := limit.hom_ext fun y => by
    simp only [limit.lift_π, limit.lift_π_assoc, Category.assoc]
    let c₃ : IsCartesian π (u ≫ v) (pbMap π (u ≫ v) y) :=
      IsPreFibered.pullbackMap.IsCartesian y.2 (u ≫ v)
    let hl := @IsHomLift.comp _ _ _ _ π _ _ _ _ _ _ u v (pbMap π u (pbObj π v y)) (pbMap π v y)
      (IsPreFibered.pullbackMap.IsCartesian (pbObj π v y).2 u).toIsHomLift
      (IsPreFibered.pullbackMap.IsCartesian y.2 v).toIsHomLift
    let χ := @IsCartesian.map _ _ _ _ π _ _ _ _ (u ≫ v) (pbMap π (u ≫ v) y) c₃ _
      (pbMap π u (pbObj π v y) ≫ pbMap π v y) hl
    have hw := limit.w (Fiber.fiberInclusion (p := π) (S := i₁) ⋙ F)
      (⟨χ, @IsCartesian.map_isHomLift _ _ _ _ π _ _ _ _ (u ≫ v) (pbMap π (u ≫ v) y) c₃ _
        (pbMap π u (pbObj π v y) ≫ pbMap π v y) hl⟩ : pbObj π u (pbObj π v y) ⟶ pbObj π (u ≫ v) y)
    have hw' : limit.π (Fiber.fiberInclusion (p := π) (S := i₁) ⋙ F) (pbObj π u (pbObj π v y)) ≫
        F.map χ = limit.π (Fiber.fiberInclusion (p := π) (S := i₁) ⋙ F) (pbObj π (u ≫ v) y) := hw
    rw [← hw', Category.assoc, ← F.map_comp,
      @IsCartesian.fac _ _ _ _ π _ _ _ _ (u ≫ v) (pbMap π (u ≫ v) y) c₃ _
        (pbMap π u (pbObj π v y) ≫ pbMap π v y) hl, F.map_comp]
end

theorem main :
    ∀ {I : Type u₁} {J : Type u₂} {C : Type u₃}
      [Category.{v₁} I] [Category.{v₂} J] [Category.{v₃} C]
      (π : J ⥤ I) [π.IsFibered] (F : J ⥤ C)
      [HasLimit F] [∀ i : I, HasLimit (Fiber.fiberInclusion (p := π) (S := i) ⋙ F)]
      [HasLimit (fiberLimitFunctor π F)],
      Nonempty (limit F ≅ limit (fiberLimitFunctor π F)) := by
  sorry

end OMA.S_mo_497244
