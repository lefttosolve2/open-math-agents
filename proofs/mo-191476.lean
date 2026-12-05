import OMAStatements.S_mo_191476
import Mathlib

/-!
Forward: the components of a section are loop-invariant by naturality.
Backward: pick in every connected component a base point r y with a path γ y : r y ⟶ y and
transport the chosen loop-invariant splitting σ (r y) along γ y; loop invariance makes the result
natural, and naturality of p shows it is a section.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by
  intro C _ A _ G H i p _ _ _
  constructor
  · rintro ⟨s, hs⟩ x
    refine ⟨s.app x, ?_, fun ℓ => s.naturality ℓ⟩
    rw [← NatTrans.comp_app, hs, NatTrans.id_app]
  · intro h
    choose σ hσp hσl using h
    obtain ⟨r, γ, hr⟩ : ∃ (r : C → C) (_ : ∀ y, r y ⟶ y), ∀ y y' (_ : y ⟶ y'), r y = r y' := by
      refine ⟨fun y => @Classical.epsilon C ⟨y⟩ (fun z => Nonempty (z ⟶ y)),
        fun y => Classical.choice
          (@Classical.epsilon_spec C (fun z => Nonempty (z ⟶ y)) ⟨y, ⟨𝟙 y⟩⟩), ?_⟩
      intro y y' f
      have e : (fun z => Nonempty (z ⟶ y)) = (fun z => Nonempty (z ⟶ y')) :=
        funext fun z => propext ⟨fun ⟨g⟩ => ⟨g ≫ f⟩, fun ⟨g⟩ => ⟨g ≫ Groupoid.inv f⟩⟩
      exact congrArg (@Classical.epsilon C ⟨y⟩) e
    have key : ∀ (x0 x0' : C), x0 = x0' → ∀ (y y' : C) (g : x0 ⟶ y) (g' : x0' ⟶ y') (f : y ⟶ y'),
        H.map f ≫ (H.map (Groupoid.inv g') ≫ σ x0' ≫ G.map g') =
          (H.map (Groupoid.inv g) ≫ σ x0 ≫ G.map g) ≫ G.map f := by
      rintro x0 _ rfl y y' g g' f
      have e := hσl x0 (g ≫ f ≫ Groupoid.inv g')
      have e2 := congrArg (fun t => H.map (Groupoid.inv g) ≫ t ≫ G.map g') e
      simp only [CategoryTheory.Functor.map_comp, Category.assoc] at e2
      have h1 : H.map (Groupoid.inv g) ≫ H.map g = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Groupoid.inv_comp, CategoryTheory.Functor.map_id]
      have h2 : G.map (Groupoid.inv g') ≫ G.map g' = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Groupoid.inv_comp, CategoryTheory.Functor.map_id]
      rw [← Category.assoc (H.map (Groupoid.inv g)) (H.map g), h1, Category.id_comp,
        h2, Category.comp_id] at e2
      simp only [Category.assoc]
      exact e2
    refine ⟨{ app := fun y => H.map (Groupoid.inv (γ y)) ≫ σ (r y) ≫ G.map (γ y)
              naturality := fun y y' f => key (r y) (r y') (hr y y' f) y y' (γ y) (γ y') f }, ?_⟩
    refine NatTrans.ext (funext fun y => ?_)
    rw [NatTrans.comp_app, NatTrans.id_app]
    dsimp only
    rw [Category.assoc, Category.assoc, p.naturality, ← Category.assoc (σ (r y)), hσp,
      Category.id_comp, ← CategoryTheory.Functor.map_comp, Groupoid.inv_comp, CategoryTheory.Functor.map_id]
