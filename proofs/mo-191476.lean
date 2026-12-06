import OMAStatements.S_mo_191476
import Mathlib
open CategoryTheory
namespace OMA.S_mo_191476

theorem nat_aux.{u, v, w} {C : Type u} [Groupoid.{v} C] (G H : C ⥤ GrpCat.{w}) (x0 : C)
    (σ : H.obj x0 ⟶ G.obj x0) (hσ : ∀ ℓ : x0 ⟶ x0, H.map ℓ ≫ σ = σ ≫ G.map ℓ)
    {y z : C} (φy : x0 ⟶ y) (φz : x0 ⟶ z) (f : y ⟶ z) :
    H.map f ≫ (H.map (Groupoid.inv φz) ≫ σ ≫ G.map φz) =
      (H.map (Groupoid.inv φy) ≫ σ ≫ G.map φy) ≫ G.map f := by
  have h := hσ (φy ≫ f ≫ Groupoid.inv φz)
  have e1 : H.map f ≫ H.map (Groupoid.inv φz) =
      H.map (Groupoid.inv φy) ≫ H.map (φy ≫ f ≫ Groupoid.inv φz) := by
    rw [← H.map_comp, ← H.map_comp, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]
  have e2 : G.map (φy ≫ f ≫ Groupoid.inv φz) ≫ G.map φz = G.map φy ≫ G.map f := by
    rw [← G.map_comp, ← G.map_comp, Category.assoc, Category.assoc, Groupoid.inv_comp,
      Category.comp_id]
  calc H.map f ≫ (H.map (Groupoid.inv φz) ≫ σ ≫ G.map φz)
      = (H.map f ≫ H.map (Groupoid.inv φz)) ≫ σ ≫ G.map φz := by simp only [Category.assoc]
    _ = H.map (Groupoid.inv φy) ≫ (H.map (φy ≫ f ≫ Groupoid.inv φz) ≫ σ) ≫ G.map φz := by
        rw [e1]; simp only [Category.assoc]
    _ = H.map (Groupoid.inv φy) ≫ σ ≫ (G.map (φy ≫ f ≫ Groupoid.inv φz) ≫ G.map φz) := by
        rw [h]; simp only [Category.assoc]
    _ = _ := by rw [e2]; simp only [Category.assoc]

end OMA.S_mo_191476

open OMA.S_mo_191476 in
theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by
  intro C _ A _ G H i p _ _ _
  constructor
  · rintro ⟨s, hs⟩ x
    refine ⟨s.app x, ?_, fun ℓ => s.naturality ℓ⟩
    have := congrArg (fun t => NatTrans.app t x) hs
    simpa using this
  · intro hloc
    choose σ hσp hσ using hloc
    let st : Setoid C := ⟨fun x y => Nonempty (x ⟶ y),
      ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨Groupoid.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩
    let rep : C → C := fun y => (Quotient.mk st y).out
    have hrep : ∀ y, Nonempty (rep y ⟶ y) := fun y => Quotient.mk_out (s := st) y
    let φ : ∀ y, rep y ⟶ y := fun y => (hrep y).some
    have hrepeq : ∀ {y z : C} (f : y ⟶ z), rep y = rep z := by
      intro y z f
      show (Quotient.mk st y).out = (Quotient.mk st z).out
      rw [Quotient.sound (show st.r y z from ⟨f⟩)]
    let sa : ∀ y, H.obj y ⟶ G.obj y := fun y =>
      H.map (Groupoid.inv (φ y)) ≫ σ (rep y) ≫ G.map (φ y)
    have key : ∀ {y z : C} (f : y ⟶ z) (a b : C) (hab : a = b) (φa : a ⟶ y) (φb : b ⟶ z),
        H.map f ≫ (H.map (Groupoid.inv φb) ≫ σ b ≫ G.map φb) =
          (H.map (Groupoid.inv φa) ≫ σ a ≫ G.map φa) ≫ G.map f := by
      intro y z f a b hab φa φb
      subst hab
      exact nat_aux G H a (σ a) (hσ a) φa φb f
    refine ⟨{ app := sa, naturality := fun y z f => key f (rep y) (rep z) (hrepeq f) (φ y) (φ z) }, ?_⟩
    ext y : 2
    simp only [NatTrans.comp_app, NatTrans.id_app]
    show (H.map (Groupoid.inv (φ y)) ≫ σ (rep y) ≫ G.map (φ y)) ≫ p.app y = 𝟙 _
    rw [Category.assoc, Category.assoc, p.naturality, ← Category.assoc (σ (rep y)), hσp,
      Category.id_comp, ← H.map_comp, Groupoid.inv_comp, H.map_id]
