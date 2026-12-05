import OMAStatements.S_mo_191476
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by
  classical
  intro C _ A _ G H i p hi hp hex
  constructor
  · rintro ⟨s, hs⟩ x
    exact ⟨s.app x, congrArg (fun t : H ⟶ H => t.app x) hs, fun l => s.naturality l⟩
  · intro h
    let R : Setoid C :=
      ⟨fun x y => Nonempty (x ⟶ y),
        ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨Groupoid.inv f⟩,
          fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩
    let q : C → Quotient R := Quotient.mk R
    let b : Quotient R → C := Quotient.out
    let t (x : C) : b (q x) ⟶ x :=
      Classical.choice (Quotient.exact (Quotient.out_eq (q x)))
    let σ (k : Quotient R) := (h (b k)).choose
    have hσ (k : Quotient R) : σ k ≫ p.app (b k) = 𝟙 _ :=
      (h (b k)).choose_spec.1
    have hloop (k : Quotient R) (l : b k ⟶ b k) :
        H.map l ≫ σ k = σ k ≫ G.map l := (h (b k)).choose_spec.2 l
    let app (x : C) := H.map (Groupoid.inv (t x)) ≫ σ (q x) ≫ G.map (t x)
    have transport {x y : C} (f : x ⟶ y) (k j : Quotient R) (e : k = j)
        (tx : b k ⟶ x) (ty : b j ⟶ y) :
        H.map f ≫ (H.map (Groupoid.inv ty) ≫ σ j ≫ G.map ty) =
        (H.map (Groupoid.inv tx) ≫ σ k ≫ G.map tx) ≫ G.map f := by
      subst j
      let l := tx ≫ f ≫ Groupoid.inv ty
      have h₁ : Groupoid.inv tx ≫ l = f ≫ Groupoid.inv ty := by simp [l, ← Category.assoc]
      have h₂ : l ≫ ty = tx ≫ f := by simp [l, Category.assoc]
      have hl := congrArg (fun z => H.map (Groupoid.inv tx) ≫ z ≫ G.map ty) (hloop k l)
      simp only [Category.assoc] at hl ⊢
      rw [← H.map_comp_assoc, h₁, H.map_comp_assoc] at hl
      rw [← G.map_comp, h₂, G.map_comp] at hl
      exact hl
    have nat {x y : C} (f : x ⟶ y) : H.map f ≫ app y = app x ≫ G.map f :=
      transport f (q x) (q y) (Quotient.sound (s := R) (show Nonempty (x ⟶ y) from ⟨f⟩)) (t x) (t y)
    let s : H ⟶ G := { app := app, naturality := fun {_ _} f => nat f }
    refine ⟨s, NatTrans.ext (funext fun x => ?_)⟩
    change app x ≫ p.app x = 𝟙 _
    simp only [app, Category.assoc, p.naturality]
    rw [← Category.assoc (σ (q x)), hσ, Category.id_comp, ← H.map_comp, Groupoid.inv_comp, H.map_id]
