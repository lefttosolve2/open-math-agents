import OMAStatements.S_mo_188179
import Mathlib

open CategoryTheory Category Functor OMA.S_mo_188179

theorem OMA.solution : type_of% @OMA.S_mo_188179.main := by
  intro C D E H _ _ _ _ G F G' F' G'' F'' a b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U T
    have hnat : ∀ {X Y : C} (f : X ⟶ Y),
        G'.map f ≫ (G'.map (a.unit.app Y ≫ T.app (G.obj Y)) ≫ b.counit.app (U.obj (G.obj Y))) =
        (G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X))) ≫
          U.map (G.map f) := by
      intro X Y f
      have h1 : f ≫ a.unit.app Y ≫ T.app (G.obj Y) =
          (a.unit.app X ≫ T.app (G.obj X)) ≫ F'.map (U.map (G.map f)) := by
        have e1 := a.unit.naturality f
        have e2 := T.naturality (G.map f)
        simp only [Functor.id_map, Functor.comp_map] at e1 e2
        rw [← assoc, e1, assoc, e2, assoc]
      have h3 := b.counit.naturality (U.map (G.map f))
      simp only [Functor.comp_map, Functor.id_map] at h3
      rw [← assoc, ← G'.map_comp, h1, G'.map_comp, assoc, assoc, h3]
    let S : G' ⟶ G ⋙ U :=
      { app := fun X => G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X))
        naturality := fun X Y f => hnat f }
    refine ⟨S, ⟨?_, fun X => rfl⟩, ?_⟩
    · intro X
      have := (b.homEquiv X (U.obj (G.obj X))).apply_symm_apply (a.unit.app X ≫ T.app (G.obj X))
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] at this
      exact this
    · rintro S' ⟨-, hS'⟩
      ext X
      rw [hS' X]
  · intro X
    simp
  · intro U V T T' S S' h1 h2 X
    have e := T'.naturality (S.app X)
    simp only [Functor.comp_map] at e
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.map_comp]
    rw [← assoc, h2 X, assoc, ← e, ← assoc, h1 X, assoc]
    rfl
  · intro U V θ T S h X
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.map_comp]
    rw [← assoc, h X, assoc]
