import OMAStatements.S_mo_188179

open CategoryTheory Category Functor OMA.S_mo_188179

theorem OMA.solution : type_of% @OMA.S_mo_188179.main := by
  intro C D E H instC instD instE instH G F G' F' G'' F'' a b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U T
    let S : G' ⟶ G ⋙ U :=
      { app := fun X => (b.homEquiv X (U.obj (G.obj X))).symm
          (a.unit.app X ≫ T.app (G.obj X))
        naturality := by
          intro X Y f
          apply (b.homEquiv X (U.obj (G.obj Y))).injective
          rw [b.homEquiv_naturality_left, b.homEquiv_naturality_right]
          change f ≫ b.homEquiv Y (U.obj (G.obj Y)) (_ : G'.obj Y ⟶ U.obj (G.obj Y)) =
            b.homEquiv X (U.obj (G.obj X)) (_ : G'.obj X ⟶ U.obj (G.obj X)) ≫
              (U ⋙ F').map (G.map f)
          simp only [Equiv.apply_symm_apply, assoc]
          rw [← T.naturality, ← a.unit_naturality_assoc] }
    refine ⟨S, ?_, ?_⟩
    · constructor
      · intro X
        change b.homEquiv X (U.obj (G.obj X))
          ((b.homEquiv X (U.obj (G.obj X))).symm
            (a.unit.app X ≫ T.app (G.obj X))) = _
        exact Equiv.apply_symm_apply _ _
      · intro X
        rfl
    · intro S' hS'
      ext X
      exact hS'.2 X
  · intro X
    simp
  · intro U V T T' S S' h h' X
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj, Functor.map_comp, ← assoc]
    have ht := T'.naturality (S.app X)
    change F'.map (S.app X) ≫ T'.app (U.obj (G.obj X)) =
      T'.app (G'.obj X) ≫ F''.map (V.map (S.app X)) at ht
    rw [h' X, assoc, ← ht, ← assoc, h X]
  · intro U V θ T S h X
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.map_comp, ← assoc]
    rw [h X]
