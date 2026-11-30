import OMAStatements.S_mo_271198
import Mathlib

-- Problem: MathOverflow 271198 (Are left and right Kan extensions ever isomorphic?)
-- Credit: @scott-cmd11

theorem OMA.solution : type_of% @OMA.S_mo_271198.main := by
  open CategoryTheory CategoryTheory.Limits in
  refine ⟨Discrete PUnit, inferInstance, Discrete PUnit, inferInstance, Type 0, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let F : Discrete PUnit ⥤ Type 0 := (Functor.const (Discrete PUnit)).obj PUnit
  let G : Discrete PUnit ⥤ Discrete PUnit := 𝟭 (Discrete PUnit)
  have hF_full : F.Full :=
    { map_surjective := fun {X Y} f => by
        cases X; cases Y
        refine ⟨𝟙 _, ?_⟩
        ext x
        cases x
        rfl }
  have hF_faith : F.Faithful :=
    { map_injective := fun {X Y} f g _ => Subsingleton.elim f g }
  have hG_full : G.Full := inferInstance
  have hG_faith : G.Faithful := inferInstance
  let η : F ⟶ G ⋙ F := (Functor.leftUnitor F).inv
  let ε : G ⋙ F ⟶ F := (Functor.leftUnitor F).hom
  have hL : F.IsLeftKanExtension η := by
    refine ⟨⟨IsInitial.ofUniqueHom
      (fun s => StructuredArrow.homMk (s.hom ≫ (Functor.leftUnitor s.right).hom) (by
        ext x y
        rfl)) ?_⟩⟩
    intro s m
    ext x y
    have hm := congrArg (fun t => (t.app x) y) m.w
    exact hm
  have hR : F.IsRightKanExtension ε := by
    refine ⟨⟨IsTerminal.ofUniqueHom
      (fun s => CostructuredArrow.homMk ((Functor.leftUnitor s.left).inv ≫ s.hom) (by
        ext x y
        rfl)) ?_⟩⟩
    intro s m
    ext x y
    have hm := congrArg (fun t => (t.app x) y) m.w
    exact hm
  exact ⟨F, G, hF_full, hF_faith, hG_full, hG_faith, F, F, η, ε, hL, hR, ⟨Iso.refl F⟩⟩
