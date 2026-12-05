import OMAStatements.S_mo_387210
import Mathlib

/-!
Forward directions: `Adjunction.whiskerRight` and `Adjunction.whiskerLeft`.
Backward directions: specialise to the category of types. For postcomposition, evaluate the
unit and counit at constant functors. For precomposition, evaluate them at corepresentable
functors on identities (a Yoneda argument), and transport the triangle identities.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_387210.main := by
  intro C D _ _ L R
  constructor
  · constructor
    · rintro ⟨adj⟩ K _
      exact ⟨adj.whiskerRight K⟩
    · intro h
      obtain ⟨adj⟩ := h (Type _)
      let η : ∀ X : C, X ⟶ R.obj (L.obj X) := fun X =>
        (adj.unit.app ((Functor.const _).obj X)).app PUnit
      let ε : ∀ Y : D, L.obj (R.obj Y) ⟶ Y := fun Y =>
        (adj.counit.app ((Functor.const _).obj Y)).app PUnit
      refine ⟨{ unit := { app := η, naturality := ?_ }
                counit := { app := ε, naturality := ?_ }
                left_triangle_components := ?_
                right_triangle_components := ?_ }⟩
      · intro X Y f
        exact NatTrans.congr_app (adj.unit.naturality ((Functor.const _).map f)) PUnit
      · intro X Y f
        exact NatTrans.congr_app (adj.counit.naturality ((Functor.const _).map f)) PUnit
      · intro X
        have h1 : L.map (R.map (𝟙 (L.obj X))) ≫ ε (L.obj X) =
            (adj.counit.app ((Functor.const _).obj X ⋙ L)).app PUnit ≫ 𝟙 (L.obj X) :=
          NatTrans.congr_app (adj.counit.naturality (Functor.constComp _ X L).hom) PUnit
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h1
        have h3 : ε (L.obj X) = (adj.counit.app ((Functor.const _).obj X ⋙ L)).app PUnit :=
          h1.trans (Category.comp_id _)
        have h2 : L.map (η X) ≫ (adj.counit.app ((Functor.const _).obj X ⋙ L)).app PUnit =
            𝟙 (L.obj X) :=
          NatTrans.congr_app (adj.left_triangle_components ((Functor.const _).obj X)) PUnit
        show L.map (η X) ≫ ε (L.obj X) = 𝟙 (L.obj X)
        rw [h3]
        exact h2
      · intro Y
        have h1 : 𝟙 (R.obj Y) ≫ (adj.unit.app ((Functor.const _).obj Y ⋙ R)).app PUnit =
            η (R.obj Y) ≫ R.map (L.map (𝟙 (R.obj Y))) :=
          NatTrans.congr_app (adj.unit.naturality (Functor.constComp _ Y R).inv) PUnit
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h1
        have h3 : (adj.unit.app ((Functor.const _).obj Y ⋙ R)).app PUnit = η (R.obj Y) :=
          (Category.id_comp _).symm.trans h1
        have h2 : (adj.unit.app ((Functor.const _).obj Y ⋙ R)).app PUnit ≫ R.map (ε Y) =
            𝟙 (R.obj Y) :=
          NatTrans.congr_app (adj.right_triangle_components ((Functor.const _).obj Y)) PUnit
        show η (R.obj Y) ≫ R.map (ε Y) = 𝟙 (R.obj Y)
        rw [← h3]
        exact h2
  · constructor
    · rintro ⟨adj⟩ E _
      exact ⟨adj.whiskerLeft E⟩
    · intro h
      obtain ⟨adj⟩ := h (Type _)
      let η : ∀ W : C, W ⟶ R.obj (L.obj W) := fun W =>
        (adj.unit.app (coyoneda.obj (Opposite.op W))).app W (𝟙 W)
      let ε : ∀ Z : D, L.obj (R.obj Z) ⟶ Z := fun Z =>
        (adj.counit.app (coyoneda.obj (Opposite.op (L.obj (R.obj Z))))).app Z
          (𝟙 (L.obj (R.obj Z)))
      have U : ∀ (F : C ⥤ Type _) (W : C) (a : F.obj W),
          (adj.unit.app F).app W a = F.map (η W) a := by
        intro F W a
        have h := types_congr_hom
          (NatTrans.congr_app (adj.unit.naturality (coyonedaEquiv.symm a)) W) (𝟙 W)
        calc (adj.unit.app F).app W a = (adj.unit.app F).app W (F.map (𝟙 W) a) := by
              rw [Functor.map_id_apply]
          _ = F.map (η W) a := h
      have V : ∀ (G : D ⥤ Type _) (Z : D) (a : G.obj (L.obj (R.obj Z))),
          (adj.counit.app G).app Z a = G.map (ε Z) a := by
        intro G Z a
        have h := types_congr_hom
          (NatTrans.congr_app (adj.counit.naturality (coyonedaEquiv.symm a)) Z)
          (𝟙 (L.obj (R.obj Z)))
        calc (adj.counit.app G).app Z a
            = (adj.counit.app G).app Z (G.map (𝟙 (L.obj (R.obj Z))) a) := by
              rw [Functor.map_id_apply]
          _ = G.map (ε Z) a := h
      refine ⟨{ unit := { app := η, naturality := ?_ }
                counit := { app := ε, naturality := ?_ }
                left_triangle_components := ?_
                right_triangle_components := ?_ }⟩
      · intro W W' f
        have h1 := U (coyoneda.obj (Opposite.op W)) W' f
        have h2 := types_congr_hom
          ((adj.unit.app (coyoneda.obj (Opposite.op W))).naturality f) (𝟙 W)
        calc f ≫ η W' = (adj.unit.app (coyoneda.obj (Opposite.op W))).app W' f := h1.symm
          _ = (adj.unit.app (coyoneda.obj (Opposite.op W))).app W' (𝟙 W ≫ f) := by
              rw [Category.id_comp]
          _ = η W ≫ R.map (L.map f) := h2
      · intro Z Z' g
        have h1 := V (coyoneda.obj (Opposite.op (L.obj (R.obj Z)))) Z' (L.map (R.map g))
        have h2 := types_congr_hom
          ((adj.counit.app (coyoneda.obj (Opposite.op (L.obj (R.obj Z))))).naturality g)
          (𝟙 (L.obj (R.obj Z)))
        calc L.map (R.map g) ≫ ε Z'
            = (adj.counit.app (coyoneda.obj (Opposite.op (L.obj (R.obj Z))))).app Z'
                (L.map (R.map g)) := h1.symm
          _ = (adj.counit.app (coyoneda.obj (Opposite.op (L.obj (R.obj Z))))).app Z'
                (𝟙 (L.obj (R.obj Z)) ≫ L.map (R.map g)) := by
              rw [Category.id_comp]
          _ = ε Z ≫ g := h2
      · intro X
        have h := types_congr_hom
          (NatTrans.congr_app (adj.right_triangle_components (coyoneda.obj (Opposite.op (L.obj X))))
            X) (𝟙 (L.obj X))
        have h1 := U (L ⋙ coyoneda.obj (Opposite.op (L.obj X))) X (𝟙 (L.obj X))
        have h2 := V (coyoneda.obj (Opposite.op (L.obj X))) (L.obj X) (L.map (η X))
        calc L.map (η X) ≫ ε (L.obj X)
            = (adj.counit.app (coyoneda.obj (Opposite.op (L.obj X)))).app (L.obj X)
                (L.map (η X)) := h2.symm
          _ = (adj.counit.app (coyoneda.obj (Opposite.op (L.obj X)))).app (L.obj X)
                (𝟙 (L.obj X) ≫ L.map (η X)) := by
              rw [Category.id_comp]
          _ = (adj.counit.app (coyoneda.obj (Opposite.op (L.obj X)))).app (L.obj X)
                ((adj.unit.app (L ⋙ coyoneda.obj (Opposite.op (L.obj X)))).app X
                  (𝟙 (L.obj X))) :=
              congrArg (fun x => (adj.counit.app (coyoneda.obj (Opposite.op (L.obj X)))).app
                (L.obj X) x) h1.symm
          _ = 𝟙 (L.obj X) := h
      · intro Z
        have h := types_congr_hom
          (NatTrans.congr_app (adj.left_triangle_components (coyoneda.obj (Opposite.op (R.obj Z))))
            Z) (𝟙 (R.obj Z))
        have h1 := U (coyoneda.obj (Opposite.op (R.obj Z))) (R.obj Z) (𝟙 (R.obj Z))
        have h2 := V (R ⋙ coyoneda.obj (Opposite.op (R.obj Z))) Z (η (R.obj Z))
        calc η (R.obj Z) ≫ R.map (ε Z)
            = (adj.counit.app (R ⋙ coyoneda.obj (Opposite.op (R.obj Z)))).app Z
                (η (R.obj Z)) := h2.symm
          _ = (adj.counit.app (R ⋙ coyoneda.obj (Opposite.op (R.obj Z)))).app Z
                (𝟙 (R.obj Z) ≫ η (R.obj Z)) := by
              rw [Category.id_comp]
          _ = (adj.counit.app (R ⋙ coyoneda.obj (Opposite.op (R.obj Z)))).app Z
                ((adj.unit.app (coyoneda.obj (Opposite.op (R.obj Z)))).app (R.obj Z)
                  (𝟙 (R.obj Z))) :=
              congrArg (fun x => (adj.counit.app (R ⋙ coyoneda.obj (Opposite.op (R.obj Z)))).app
                Z x) h1.symm
          _ = 𝟙 (R.obj Z) := h
