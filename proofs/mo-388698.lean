import OMAStatements.S_mo_388698

namespace OMA.X_mo_388698
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_388698

universe u
variable {S X : Scheme.{u}} (π : X ⟶ S) (G : Type u)

private noncomputable abbrev compCofan : Cofan (fun _ : G => X) :=
  Cofan.mk (pullback π (structureMap S G)) (component π)

private theorem component_fst (g : G) : component π g ≫ pullback.fst π (structureMap S G) = 𝟙 X := by
  exact pullback.lift_fst _ _ _

private noncomputable def compColimit [Finite G] : IsColimit (compCofan π G) := by
  have h := FinitaryPreExtensive.isUniversal_finiteCoproducts
    (coproductIsCoproduct (fun _ : G => S))
  refine (h.nonempty_isColimit_of_isPullback_left
    (fun _ => 𝟙 S) (structureMap S G) π (fun _ => 𝟙 X) (fun _ => π)
    (fun _ => IsPullback.of_id_fst (f := π)) (IsPullback.of_hasPullback _ _)
    (compCofan π G) (Iso.refl _) ?_ ?_ ?_).some
  · intro g
    simp [structureMap]
  · intro g
    simpa [compCofan, Cofan.inj] using component_fst π G g
  · intro g
    rw [Iso.refl_hom, Category.id_comp]
    exact pullback.lift_snd _ _ _

variable [Group G] [Finite G]

private noncomputable def fromRep (ρ : G →* Aut (Over.mk π)) : SchemeAction π G := by
  let c := compColimit π G
  let a : pullback π (structureMap S G) ⟶ X := Cofan.IsColimit.desc c fun g => (ρ g).hom.left
  have ha (g : G) : component π g ≫ a = (ρ g).hom.left :=
    Cofan.IsColimit.fac c _ g
  refine ⟨a, ?_, ?_, ?_⟩
  · apply Cofan.IsColimit.hom_ext c
    intro g
    change component π g ≫ (a ≫ π) =
      component π g ≫ (pullback.fst π (structureMap S G) ≫ π)
    rw [← Category.assoc, ha, ← Category.assoc, component_fst π G g, Category.id_comp]
    exact Over.w (ρ g).hom
  · rw [ha, map_one]
    rfl
  · intro g h
    rw [ha, ha, ha, map_mul]
    rfl

private theorem fromRep_component (ρ : G →* Aut (Over.mk π)) (g : G) :
    component π g ≫ (fromRep π G ρ).val = (ρ g).hom.left :=
  Cofan.IsColimit.fac (compColimit π G) _ g

private noncomputable def actionIso (a : SchemeAction π G) (g : G) : Aut (Over.mk π) := by
  let f (g : G) : X ⟶ X := component π g ≫ a.val
  have hover (g : G) : f g ≫ π = π := by
    dsimp [f]
    rw [Category.assoc, a.property.1, ← Category.assoc, component_fst π G, Category.id_comp]
  have unit : f 1 = 𝟙 X := a.property.2.1
  have mul (g h : G) : f (g * h) = f h ≫ f g := a.property.2.2 g h
  refine Over.isoMk ⟨f g, f g⁻¹, ?_, ?_⟩ (hover g)
  · change f g ≫ f g⁻¹ = 𝟙 X
    rw [← mul, inv_mul_cancel, unit]
  · change f g⁻¹ ≫ f g = 𝟙 X
    rw [← mul, mul_inv_cancel, unit]

private noncomputable def toRep (a : SchemeAction π G) : G →* Aut (Over.mk π) where
  toFun := actionIso π G a
  map_one' := by
    apply Aut.ext
    apply Over.OverMorphism.ext
    exact a.property.2.1
  map_mul' g h := by
    apply Aut.ext
    apply Over.OverMorphism.ext
    exact a.property.2.2 g h

private noncomputable def repEquiv : (G →* Aut (Over.mk π)) ≃ SchemeAction π G where
  toFun := fromRep π G
  invFun := toRep π G
  left_inv ρ := by
    ext g
    exact fromRep_component π G ρ g
  right_inv a := by
    apply Subtype.ext
    apply Cofan.IsColimit.hom_ext (compColimit π G)
    exact fromRep_component π G (toRep π G a)

end OMA.X_mo_388698

open OMA.X_mo_388698 in
theorem OMA.solution : type_of% @OMA.S_mo_388698.main := by
  intro S X π G _ _
  exact ⟨repEquiv π G, fromRep_component π G⟩
