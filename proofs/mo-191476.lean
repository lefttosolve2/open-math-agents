import OMAStatements.S_mo_191476
open OMA.S_mo_191476
open CategoryTheory
universe u v w
namespace OMAAux_S_mo_191476
open CategoryTheory
theorem main_aux : ∀ (C : Type u) [Groupoid.{v} C] (A : Type w) [CommGroup A]
    (G H : C ⥤ GrpCat.{w})
    (i : (Functor.const C).obj (GrpCat.of A) ⟶ G) (p : G ⟶ H),
    (∀ x, Function.Injective (i.app x)) →
    (∀ x, Function.Surjective (p.app x)) →
    (∀ x (g : G.obj x), p.app x g = 1 ↔ ∃ a : A, i.app x a = g) →
    ((∃ s : H ⟶ G, s ≫ p = 𝟙 H) ↔
      ∀ x : C, ∃ σ : H.obj x ⟶ G.obj x,
        σ ≫ p.app x = 𝟙 (H.obj x) ∧
        ∀ ℓ : x ⟶ x, H.map ℓ ≫ σ = σ ≫ G.map ℓ)  := by
  intro C _ A _ G H i p _ _ _
  constructor
  · rintro ⟨s, hs⟩ x
    refine ⟨s.app x, ?_, fun l => s.naturality l⟩
    have := congrArg (fun t : H ⟶ H => t.app x) hs
    simpa using this
  · intro h
    let st : Setoid C := ⟨fun x y => Nonempty (x ⟶ y),
      ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨Groupoid.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩
    let r : C → C := fun x => (Quotient.mk st x).out
    have hr : ∀ x, Nonempty (r x ⟶ x) := fun x => Quotient.mk_out (s := st) x
    let γ : ∀ x, r x ⟶ x := fun x => Classical.choice (hr x)
    choose σ hσ hσl using h
    let s : ∀ x, H.obj x ⟶ G.obj x := fun x =>
      H.map (Groupoid.inv (γ x)) ≫ σ (r x) ≫ G.map (γ x)
    have key : ∀ (x y : C) (z w : C) (hzw : z = w) (a : z ⟶ x) (b : w ⟶ y) (f : x ⟶ y),
        H.map f ≫ H.map (Groupoid.inv b) ≫ σ w ≫ G.map b
          = (H.map (Groupoid.inv a) ≫ σ z ≫ G.map a) ≫ G.map f := by
      intro x y z w hzw a b f
      subst hzw
      have h1 : f ≫ Groupoid.inv b = Groupoid.inv a ≫ (a ≫ f ≫ Groupoid.inv b) := by
        simp [Groupoid.inv_eq_inv]
      have h2 : (a ≫ f ≫ Groupoid.inv b) ≫ b = a ≫ f := by
        simp [Groupoid.inv_eq_inv]
      rw [← Category.assoc (H.map f), ← H.map_comp, h1, H.map_comp, Category.assoc,
        ← Category.assoc (H.map (a ≫ f ≫ Groupoid.inv b)), hσl, Category.assoc, ← G.map_comp, h2,
        G.map_comp]
      simp only [Category.assoc]
    refine ⟨{ app := s, naturality := fun x y f => ?_ }, ?_⟩
    · have e : r x = r y := by
        show (Quotient.mk st x).out = (Quotient.mk st y).out
        rw [Quotient.sound (s := st) (a := x) (b := y) ⟨f⟩]
      exact key x y (r x) (r y) e (γ x) (γ y) f
    · apply NatTrans.ext
      funext x
      show s x ≫ p.app x = 𝟙 (H.obj x)
      simp only [s, Category.assoc]
      rw [p.naturality, ← Category.assoc (σ (r x)), hσ, Category.id_comp, ← H.map_comp,
        Groupoid.inv_eq_inv, IsIso.inv_hom_id, H.map_id]
end OMAAux_S_mo_191476

theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by exact @OMAAux_S_mo_191476.main_aux
