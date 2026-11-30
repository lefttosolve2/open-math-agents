import OMAStatements.S_mo_188179

-- Problem: Functoriality of the adjoint functor construction?
-- Upstream: formal-conjectures statements/mo-188179.lean:0 (declaration OMA.S_mo_188179.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The calculus of mates for adjunctions `a : G ⊣ F`, `b : G' ⊣ F'`, `c : G'' ⊣ F''`.
1. Given `T : F ⟶ U ⋙ F'`, the formula `S_X = G'(η_X ≫ T_{GX}) ≫ ε'_{UGX}` defines a natural
   transformation (naturality of `η`, `T`, `ε'`), it is a mate of `T`
   (`η'_X ≫ F'(S_X) = η_X ≫ T_{GX}` by naturality of `η'` and the triangle identity), and it is
   unique among maps satisfying the formula.
2. Identities are mates.
3. Mates compose (naturality of `T'` applied to `S_X`).
4. Mates are compatible with whiskering by `θ : U ⟶ V`.
-/

open CategoryTheory Category Functor

theorem OMA.solution : type_of% @OMA.S_mo_188179.main := by
  intro C D E H _ _ _ _ G F G' F' G'' F'' a b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U T
    let S : G' ⟶ G ⋙ U :=
      { app := fun X => G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X))
        naturality := by
          intro X Y f
          have h1 := a.unit.naturality f
          have h2 := T.naturality (G.map f)
          have h3 := b.counit.naturality (U.map (G.map f))
          simp only [Functor.id_map, Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h1 h2 h3 ⊢
          rw [← assoc, ← G'.map_comp, ← assoc, h1, assoc, h2, ← assoc, G'.map_comp, assoc, h3,
            assoc] }
    refine ⟨S, ⟨fun X => ?_, fun X => rfl⟩, fun S' hS' => ?_⟩
    · show b.unit.app X ≫ F'.map (G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫
        b.counit.app (U.obj (G.obj X))) = a.unit.app X ≫ T.app (G.obj X)
      have h1 := b.unit.naturality (a.unit.app X ≫ T.app (G.obj X))
      simp only [Functor.id_map, Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h1
      rw [F'.map_comp, ← assoc, ← h1, assoc, b.right_triangle_components, comp_id]
    · ext X
      exact hS'.2 X
  · intro X
    simp
  · intro U V T T' S S' h1 h2 X
    have h3 := T'.naturality (S.app X)
    simp only [Functor.comp_map, Functor.comp_obj] at h3
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj, F''.map_comp]
    rw [← assoc, h2 X, assoc, ← h3, ← assoc, h1 X, assoc]
  · intro U V θ T S h X
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj, F'.map_comp]
    rw [← assoc, h X, assoc]
