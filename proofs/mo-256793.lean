import OMAStatements.S_mo_256793

-- Problem: Colimits of algebras of an endofunctor
-- Upstream: formal-conjectures statements/mo-256793.lean:0 (declaration OMA.S_mo_256793.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The category of `T`-algebras is assumed accessible, and the hypothesis says every accessible
category with small limits has small colimits. So it suffices that `T`-algebras have small
limits. They do whenever `C` does: take the limit `L` of the carriers, with structure map
`T L → L` induced by the cone `T L → T (A_j) → A_j`; the limit projections are algebra maps,
and the induced map from any cone of algebras is an algebra map (check after composing with
each projection).
-/

namespace OMA.MO256793

open CategoryTheory CategoryTheory.Limits Endofunctor

universe v u

variable {C : Type u} [Category.{v} C] {T : C ⥤ C}

section

variable {J : Type v} [SmallCategory J] (F : J ⥤ Algebra T) [HasLimit (F ⋙ Algebra.forget T)]

/-- The algebra structure on the limit of the carriers. -/
noncomputable def limStr : T.obj (limit (F ⋙ Algebra.forget T)) ⟶ limit (F ⋙ Algebra.forget T) :=
  limit.lift (F ⋙ Algebra.forget T)
    { pt := T.obj (limit (F ⋙ Algebra.forget T))
      π :=
        { app := fun j => T.map (limit.π (F ⋙ Algebra.forget T) j) ≫ (F.obj j).str
          naturality := by
            intro j k f
            have hw := (F.map f).h
            have hl := limit.w (F ⋙ Algebra.forget T) f
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
            rw [← hl]
            erw [T.map_comp, Category.assoc, Category.assoc, hw]
            rfl } }

theorem limStr_π (j : J) :
    limStr F ≫ limit.π (F ⋙ Algebra.forget T) j = T.map (limit.π (F ⋙ Algebra.forget T) j) ≫ (F.obj j).str := by
  exact limit.lift_π _ _

/-- The induced map from the apex of a cone of algebras to the limit of the carriers. -/
noncomputable def liftF (s : Cone F) : s.pt.a ⟶ limit (F ⋙ Algebra.forget T) :=
  limit.lift (F ⋙ Algebra.forget T) ((Algebra.forget T).mapCone s)

theorem liftF_π (s : Cone F) (j : J) :
    liftF F s ≫ limit.π (F ⋙ Algebra.forget T) j = (s.π.app j).f :=
  limit.lift_π _ _

theorem lift_h (s : Cone F) : T.map (liftF F s) ≫ limStr F = s.pt.str ≫ liftF F s := by
  apply limit.hom_ext
  intro j
  rw [Category.assoc, Category.assoc, limStr_π, liftF_π]
  erw [← T.map_comp_assoc, liftF_π]
  exact (s.π.app j).h

/-- The limit cone in algebras. -/
noncomputable def limCone : Cone F where
  pt := ⟨limit (F ⋙ Algebra.forget T), limStr F⟩
  π :=
    { app := fun j => ⟨limit.π (F ⋙ Algebra.forget T) j, (limStr_π F j).symm⟩
      naturality := by
        intro j k f
        apply Algebra.ext
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
          Algebra.comp_f]
        exact (limit.w (F ⋙ Algebra.forget T) f).symm }

noncomputable def limConeIsLimit : IsLimit (limCone F) where
  lift s := { f := liftF F s, h := lift_h F s }
  fac s j := by
    apply Algebra.ext
    exact liftF_π F s j
  uniq s m hm := by
    apply Algebra.ext
    apply limit.hom_ext
    intro j
    change m.f ≫ limit.π (F ⋙ Algebra.forget T) j = liftF F s ≫ limit.π (F ⋙ Algebra.forget T) j
    rw [liftF_π]
    exact congrArg Algebra.Hom.f (hm j)

theorem algebra_hasLimits [HasLimitsOfSize.{v, v} C] : HasLimitsOfSize.{v, v} (Algebra T) :=
  ⟨fun J _ => ⟨fun F => ⟨⟨limCone F, limConeIsLimit F⟩⟩⟩⟩

end

end OMA.MO256793

open CategoryTheory CategoryTheory.Limits Endofunctor OMA.MO256793 in
theorem OMA.solution : type_of% @OMA.S_mo_256793.main := by
  intro C _ κ _ _ _ T _ _ H
  haveI := algebra_hasLimits (T := T)
  exact H (Algebra T)
