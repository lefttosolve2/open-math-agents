import OMAStatements.S_mo_191476

/-!
# Proof of OMA.S_mo_191476.main

Proves that a short exact sequence of group-valued local systems `1 → A → G → H → 1`
(over a groupoid `C`) admits a global splitting `s : H ⟶ G` with `s ≫ p = 𝟙 H` if and
only if each fiber `H.obj x ⟶ G.obj x` splits by a homomorphism invariant under all
endomorphisms `ℓ : x ⟶ x`:
- (`→`) Restricting `s` to each object `x` gives `σ := s.app x`, whose loop-invariance
  is immediate from `s.naturality ℓ`.
- (`←`) Partition `C` into connected components via `Nonempty (x ⟶ y)`, choose one
  representative `rep x` per component and a morphism `γ x : rep x ⟶ x`, and transport
  `σ (rep x)` by `s.app x := H.map (Groupoid.inv (γ x)) ≫ σ (rep x) ≫ G.map (γ x)`.
  Any morphism `f : x ⟶ y` forces `rep x = rep y` and gives a loop
  `ℓ := γ x ≫ f ≫ Groupoid.inv (γ y)` at `rep x`; loop-invariance of `σ (rep x)`
  then implies naturality `H.map f ≫ s.app y = s.app x ≫ G.map f`.
-/

namespace OMA.P_mo_191476

open CategoryTheory

universe u v w

private def connSetoid (C : Type u) [Groupoid.{v} C] : Setoid C where
  r x y := Nonempty (x ⟶ y)
  iseqv :=
    { refl := fun x => ⟨𝟙 x⟩
      symm := fun ⟨f⟩ => ⟨Groupoid.inv f⟩
      trans := fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩ }

private lemma nat_aux {C : Type u} [Groupoid.{v} C] (G H : C ⥤ GrpCat.{w})
    {r₁ r₂ x y : C} (hr : r₁ = r₂) (γ₁ : r₁ ⟶ x) (γ₂ : r₂ ⟶ y) (f : x ⟶ y)
    (σ : ∀ z : C, H.obj z ⟶ G.obj z)
    (hloop : ∀ (z : C) (ℓ : z ⟶ z), H.map ℓ ≫ σ z = σ z ≫ G.map ℓ) :
    H.map f ≫ (H.map (Groupoid.inv γ₂) ≫ σ r₂ ≫ G.map γ₂) =
      (H.map (Groupoid.inv γ₁) ≫ σ r₁ ≫ G.map γ₁) ≫ G.map f := by
  subst hr
  let ℓ : r₁ ⟶ r₁ := γ₁ ≫ f ≫ Groupoid.inv γ₂
  have hℓ := hloop r₁ ℓ
  have hL : H.map (Groupoid.inv γ₁) ≫ (H.map ℓ ≫ σ r₁) ≫ G.map γ₂ =
      H.map f ≫ (H.map (Groupoid.inv γ₂) ≫ σ r₁ ≫ G.map γ₂) := by
    simp only [ℓ, Functor.map_comp, Category.assoc]
    rw [← Category.assoc (H.map (Groupoid.inv γ₁)) (H.map γ₁), ← H.map_comp,
      Groupoid.inv_comp, H.map_id, Category.id_comp]
  have hR : H.map (Groupoid.inv γ₁) ≫ (σ r₁ ≫ G.map ℓ) ≫ G.map γ₂ =
      (H.map (Groupoid.inv γ₁) ≫ σ r₁ ≫ G.map γ₁) ≫ G.map f := by
    simp only [ℓ, Functor.map_comp, Category.assoc]
    rw [← G.map_comp, Groupoid.inv_comp, G.map_id, Category.comp_id]
  calc
    H.map f ≫ (H.map (Groupoid.inv γ₂) ≫ σ r₁ ≫ G.map γ₂)
        = H.map (Groupoid.inv γ₁) ≫ (H.map ℓ ≫ σ r₁) ≫ G.map γ₂ := hL.symm
    _ = H.map (Groupoid.inv γ₁) ≫ (σ r₁ ≫ G.map ℓ) ≫ G.map γ₂ := by rw [hℓ]
    _ = (H.map (Groupoid.inv γ₁) ≫ σ r₁ ≫ G.map γ₁) ≫ G.map f := hR

theorem main : ∀ (C : Type u) [Groupoid.{v} C] (A : Type w) [CommGroup A]
    (G H : C ⥤ GrpCat.{w})
    (i : (Functor.const C).obj (GrpCat.of A) ⟶ G) (p : G ⟶ H),
    (∀ x, Function.Injective (i.app x)) →
    (∀ x, Function.Surjective (p.app x)) →
    (∀ x (g : G.obj x), p.app x g = 1 ↔ ∃ a : A, i.app x a = g) →
    ((∃ s : H ⟶ G, s ≫ p = 𝟙 H) ↔
      ∀ x : C, ∃ σ : H.obj x ⟶ G.obj x,
        σ ≫ p.app x = 𝟙 (H.obj x) ∧
        ∀ ℓ : x ⟶ x, H.map ℓ ≫ σ = σ ≫ G.map ℓ) := by
  intro C _ A _ G H i p _ _ _
  constructor
  · rintro ⟨s, hsp⟩ x
    refine ⟨s.app x, ?_, ?_⟩
    · exact NatTrans.congr_app hsp x
    · intro ℓ
      exact s.naturality ℓ
  · intro hlocal
    choose σ hsec hloop using hlocal
    let S := connSetoid C
    let rep : C → C := fun x => Quotient.out (Quotient.mk S x)
    have hγ : ∀ x : C, Nonempty (rep x ⟶ x) := fun x =>
      @Quotient.exact C S (rep x) x (Quotient.out_eq (@Quotient.mk C S x))
    let γ : ∀ x : C, rep x ⟶ x := fun x => Classical.choice (hγ x)
    refine ⟨{ app := fun x => H.map (Groupoid.inv (γ x)) ≫ σ (rep x) ≫ G.map (γ x)
              naturality := ?_ }, ?_⟩
    · intro x y f
      have hrep : rep x = rep y := by
        dsimp [rep]
        exact congr_arg Quotient.out (@Quotient.sound C S x y ⟨f⟩)
      exact nat_aux G H hrep (γ x) (γ y) f σ hloop
    · ext x
      simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc]
      rw [p.naturality (γ x), ← Category.assoc (σ (rep x)), hsec (rep x), Category.id_comp,
        ← H.map_comp, Groupoid.inv_comp, H.map_id]

end OMA.P_mo_191476

theorem OMA.solution : type_of% @OMA.S_mo_191476.main :=
  OMA.P_mo_191476.main
