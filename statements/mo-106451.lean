/-
Copyright (c) 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# MathOverflow 106451: K theory of a simplicial monoidal category, Cofinality theorem

Source: https://mathoverflow.net/questions/106451

Let `X = (d ↦ X_d)` be a simplicial symmetric monoidal category, with algebraic K-theory space
`K(X) = |d ↦ K(X_d)|` defined via Quillen's `S⁻¹S` construction `K(X_d) = |N(X_d⁻¹ X_d)|` and
Milnor geometric realization. Assume each `X_d` is a groupoid with faithful left translations
(the standard Quillen hypotheses under which `|N(X_d⁻¹ X_d)|` models the group completion
`K(X_d)`). Suppose `F : A → X` is a simplicial family of full strong symmetric monoidal functors
with each `A_d` contractible (`|N(A_d)|` contractible), which is cofinal modulo simplicial
identities: for every `n : ℕ` and `x₁ ∈ X_n`, there exist `x₂ ∈ X_n`, `y ∈ A_0`, an
`(n + 1)`-simplex `z ∈ X_{n + 1}`, and a face index `i : Fin (n + 2)` such that the `i`-th
face `d_i z` is isomorphic to `x₁ ⊗ x₂` and the opposing vertex `v_i z` is isomorphic to
`F_0 y`.

Does it follow that `K(X)` is weakly homotopy equivalent to `|d ↦ K_0(X_d)|`?
-/

namespace OMA.S_mo_106451

open CategoryTheory CategoryTheory.MonoidalCategory Opposite Simplicial

/-- A bundled small symmetric monoidal category. -/
structure SymMonCat where
  carrier : Type
  category : SmallCategory carrier
  monoidal : MonoidalCategory carrier
  symmetric : SymmetricCategory carrier

instance instCategorySymMonCat (C : SymMonCat) : SmallCategory C.carrier :=
  C.category

instance instMonoidalSymMonCat (C : SymMonCat) : MonoidalCategory C.carrier :=
  C.monoidal

instance instSymmetricSymMonCat (C : SymMonCat) : SymmetricCategory C.carrier :=
  C.symmetric

/-- A strong symmetric monoidal functor between small symmetric monoidal categories. -/
structure SymMonFunctor (C D : SymMonCat) where
  toFunctor : C.carrier ⥤ D.carrier
  braided : toFunctor.Braided

instance instBraidedSymMonFunctor {C D : SymMonCat} (F : SymMonFunctor C D) :
    F.toFunctor.Braided :=
  F.braided

/-- Identity strong symmetric monoidal functor. -/
def SymMonFunctor.id (C : SymMonCat) : SymMonFunctor C C where
  toFunctor := 𝟭 C.carrier
  braided := inferInstance

/-- Composition of strong symmetric monoidal functors. -/
def SymMonFunctor.comp {C D E : SymMonCat}
    (F : SymMonFunctor C D) (G : SymMonFunctor D E) : SymMonFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  braided := inferInstance

/-- A simplicial symmetric monoidal category. -/
structure SimplicialSymMonCat where
  obj : SimplexCategoryᵒᵖ → SymMonCat
  map : ∀ {m n : SimplexCategoryᵒᵖ}, (m ⟶ n) → SymMonFunctor (obj m) (obj n)
  map_id : ∀ m, map (𝟙 m) = SymMonFunctor.id (obj m)
  map_comp : ∀ {m n k : SimplexCategoryᵒᵖ} (f : m ⟶ n) (g : n ⟶ k),
    map (f ≫ g) = (map f).comp (map g)

/-- A simplicial family of strong symmetric monoidal functors `F_d : A_d ⥤ X_d`. -/
structure SimplicialSymMonFunctor (A X : SimplicialSymMonCat) where
  app : ∀ d : SimplexCategoryᵒᵖ, SymMonFunctor (A.obj d) (X.obj d)
  naturality : ∀ {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n),
    (A.map f).comp (app n) = (app m).comp (X.map f)

/-- Underlying object type of Quillen's `S⁻¹S` category of `C`. -/
def SInvS (C : SymMonCat) : Type :=
  C.carrier × C.carrier

/-- Pre-morphisms `(a, b) ⟶ (a', b')` in Quillen's `S⁻¹S` category. -/
def SInvSPreHom {C : SymMonCat} (x y : SInvS C) : Type :=
  Σ s : C.carrier, (s ⊗ x.1 ⟶ y.1) × (s ⊗ x.2 ⟶ y.2)

/-- Equivalence relation identifying isomorphic translation witnesses in `S⁻¹S`. -/
def SInvSRel {C : SymMonCat} (x y : SInvS C) (u v : SInvSPreHom x y) : Prop :=
  ∃ e : u.1 ≅ v.1, (e.hom ▷ x.1) ≫ v.2.1 = u.2.1 ∧ (e.hom ▷ x.2) ≫ v.2.2 = u.2.2

/-- Morphisms in Quillen's `S⁻¹S` category. -/
def SInvSHom {C : SymMonCat} (x y : SInvS C) : Type :=
  Quot (SInvSRel x y)

/-- Pre-composition on a single component of `S⁻¹S`. -/
def sInvSCompLeg {C : SymMonCat} {s₁ s₂ a b c : C.carrier}
    (f₁ : s₁ ⊗ a ⟶ b) (f₂ : s₂ ⊗ b ⟶ c) : (s₂ ⊗ s₁) ⊗ a ⟶ c :=
  (α_ s₂ s₁ a).hom ≫ (s₂ ◁ f₁) ≫ f₂

/-- Composition on pre-morphisms of `S⁻¹S`. -/
def sInvSPreComp {C : SymMonCat} {x y z : SInvS C}
    (u : SInvSPreHom x y) (v : SInvSPreHom y z) : SInvSPreHom x z :=
  ⟨v.1 ⊗ u.1, sInvSCompLeg u.2.1 v.2.1, sInvSCompLeg u.2.2 v.2.2⟩

/-- Identity morphism in `S⁻¹S`. -/
def sInvSId {C : SymMonCat} (x : SInvS C) : SInvSHom x x :=
  Quot.mk _ ⟨𝟙_ C.carrier, (λ_ x.1).hom, (λ_ x.2).hom⟩

/-- Composition of morphisms in `S⁻¹S`. -/
def sInvSComp {C : SymMonCat} {x y z : SInvS C} :
    SInvSHom x y → SInvSHom y z → SInvSHom x z :=
  let legRight : ∀ {s₁ s₂ s₂' a b c : C.carrier} (e : s₂ ≅ s₂')
      (f₁ : s₁ ⊗ a ⟶ b) (f₂ : s₂ ⊗ b ⟶ c) (f₂' : s₂' ⊗ b ⟶ c),
      (e.hom ▷ b) ≫ f₂' = f₂ →
      ((e.hom ▷ s₁) ▷ a) ≫ sInvSCompLeg f₁ f₂' = sInvSCompLeg f₁ f₂ :=
    fun {s₁ s₂ s₂' a b _} e f₁ f₂ f₂' h =>
      calc
        ((e.hom ▷ s₁) ▷ a) ≫ (α_ s₂' s₁ a).hom ≫ (s₂' ◁ f₁) ≫ f₂'
          = (((e.hom ▷ s₁) ▷ a) ≫ (α_ s₂' s₁ a).hom) ≫ (s₂' ◁ f₁) ≫ f₂' :=
            (Category.assoc _ _ _).symm
        _ = ((α_ s₂ s₁ a).hom ≫ (e.hom ▷ (s₁ ⊗ a))) ≫ (s₂' ◁ f₁) ≫ f₂' :=
            congrArg (· ≫ _) (associator_naturality_left e.hom s₁ a)
        _ = (α_ s₂ s₁ a).hom ≫ ((e.hom ▷ (s₁ ⊗ a)) ≫ (s₂' ◁ f₁)) ≫ f₂' :=
            (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
        _ = (α_ s₂ s₁ a).hom ≫ ((s₂ ◁ f₁) ≫ (e.hom ▷ b)) ≫ f₂' :=
            congrArg (fun k => (α_ s₂ s₁ a).hom ≫ k ≫ f₂') (whisker_exchange e.hom f₁).symm
        _ = (α_ s₂ s₁ a).hom ≫ (s₂ ◁ f₁) ≫ (e.hom ▷ b) ≫ f₂' :=
            congrArg _ (Category.assoc _ _ _)
        _ = (α_ s₂ s₁ a).hom ≫ (s₂ ◁ f₁) ≫ f₂ :=
            congrArg (fun k => (α_ s₂ s₁ a).hom ≫ (s₂ ◁ f₁) ≫ k) h
  let legLeft : ∀ {s₁ s₁' s₂ a b c : C.carrier} (e : s₁ ≅ s₁')
      (f₁ : s₁ ⊗ a ⟶ b) (f₁' : s₁' ⊗ a ⟶ b) (f₂ : s₂ ⊗ b ⟶ c),
      (e.hom ▷ a) ≫ f₁' = f₁ →
      ((s₂ ◁ e.hom) ▷ a) ≫ sInvSCompLeg f₁' f₂ = sInvSCompLeg f₁ f₂ :=
    fun {s₁ s₁' s₂ a _ _} e f₁ f₁' f₂ h =>
      calc
        ((s₂ ◁ e.hom) ▷ a) ≫ (α_ s₂ s₁' a).hom ≫ (s₂ ◁ f₁') ≫ f₂
          = (((s₂ ◁ e.hom) ▷ a) ≫ (α_ s₂ s₁' a).hom) ≫ (s₂ ◁ f₁') ≫ f₂ :=
            (Category.assoc _ _ _).symm
        _ = ((α_ s₂ s₁ a).hom ≫ (s₂ ◁ (e.hom ▷ a))) ≫ (s₂ ◁ f₁') ≫ f₂ :=
            congrArg (· ≫ _) (associator_naturality_middle s₂ e.hom a)
        _ = (α_ s₂ s₁ a).hom ≫ ((s₂ ◁ (e.hom ▷ a)) ≫ (s₂ ◁ f₁')) ≫ f₂ :=
            (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
        _ = (α_ s₂ s₁ a).hom ≫ (s₂ ◁ ((e.hom ▷ a) ≫ f₁')) ≫ f₂ :=
            congrArg (fun k => (α_ s₂ s₁ a).hom ≫ k ≫ f₂)
              (whiskerLeft_comp s₂ (e.hom ▷ a) f₁').symm
        _ = (α_ s₂ s₁ a).hom ≫ (s₂ ◁ f₁) ≫ f₂ :=
            congrArg (fun k => (α_ s₂ s₁ a).hom ≫ (s₂ ◁ k) ≫ f₂) h
  Quot.lift
    (fun u => Quot.lift
      (fun v => Quot.mk _ (sInvSPreComp u v))
      (fun v₁ v₂ ⟨e, h₁, h₂⟩ => Quot.sound
        ⟨whiskerRightIso e u.1,
          legRight e u.2.1 v₁.2.1 v₂.2.1 h₁,
          legRight e u.2.2 v₁.2.2 v₂.2.2 h₂⟩))
    (fun u₁ u₂ ⟨e, h₁, h₂⟩ => funext <| Quot.ind fun v => Quot.sound
      ⟨whiskerLeftIso v.1 e,
        legLeft e u₁.2.1 u₂.2.1 v.2.1 h₁,
        legLeft e u₁.2.2 u₂.2.2 v.2.2 h₂⟩)

/-- Small category structure on Quillen's `S⁻¹S`. -/
instance instCategorySInvS (C : SymMonCat) : SmallCategory (SInvS C) where
  Hom := SInvSHom
  id := sInvSId
  comp := sInvSComp
  id_comp :=
    let idLeg : ∀ {s a b : C.carrier} (f : s ⊗ a ⟶ b),
        ((ρ_ s).inv ▷ a) ≫ sInvSCompLeg (λ_ a).hom f = f :=
      fun {s a _} f =>
        calc
          ((ρ_ s).inv ▷ a) ≫ (α_ s (𝟙_ C.carrier) a).hom ≫ (s ◁ (λ_ a).hom) ≫ f
            = ((ρ_ s).inv ▷ a) ≫ ((α_ s (𝟙_ C.carrier) a).hom ≫ (s ◁ (λ_ a).hom)) ≫ f :=
              congrArg _ (Category.assoc _ _ _).symm
          _ = (((ρ_ s).inv ▷ a) ≫ (α_ s (𝟙_ C.carrier) a).hom ≫ (s ◁ (λ_ a).hom)) ≫ f :=
              (Category.assoc _ _ _).symm
          _ = (((ρ_ s).inv ▷ a) ≫ ((ρ_ s).hom ▷ a)) ≫ f :=
              congrArg (fun k => (((ρ_ s).inv ▷ a) ≫ k) ≫ f) (MonoidalCategory.triangle s a)
          _ = (((ρ_ s).inv ≫ (ρ_ s).hom) ▷ a) ≫ f :=
              congrArg (· ≫ f) (comp_whiskerRight (ρ_ s).inv (ρ_ s).hom a).symm
          _ = (𝟙 s ▷ a) ≫ f :=
              congrArg (fun k => (k ▷ a) ≫ f) (ρ_ s).inv_hom_id
          _ = 𝟙 (s ⊗ a) ≫ f :=
              congrArg (· ≫ f) (id_whiskerRight s a)
          _ = f :=
              Category.id_comp f
    Quot.ind fun u =>
      Eq.symm <| Quot.sound ⟨(ρ_ u.1).symm, idLeg u.2.1, idLeg u.2.2⟩
  comp_id :=
    let compIdLeg : ∀ {s a b : C.carrier} (f : s ⊗ a ⟶ b),
        ((λ_ s).inv ▷ a) ≫ sInvSCompLeg f (λ_ b).hom = f :=
      fun {s a b} f =>
        calc
          ((λ_ s).inv ▷ a) ≫ (α_ (𝟙_ C.carrier) s a).hom ≫ (𝟙_ C.carrier ◁ f) ≫ (λ_ b).hom
            = (((λ_ s).inv ▷ a) ≫ (α_ (𝟙_ C.carrier) s a).hom) ≫
                (𝟙_ C.carrier ◁ f) ≫ (λ_ b).hom :=
              (Category.assoc _ _ _).symm
          _ = (λ_ (s ⊗ a)).inv ≫ (𝟙_ C.carrier ◁ f) ≫ (λ_ b).hom :=
              congrArg (· ≫ _) (leftUnitor_tensor_inv s a).symm
          _ = (λ_ (s ⊗ a)).inv ≫ (λ_ (s ⊗ a)).hom ≫ f :=
              congrArg _ (leftUnitor_naturality f)
          _ = ((λ_ (s ⊗ a)).inv ≫ (λ_ (s ⊗ a)).hom) ≫ f :=
              (Category.assoc _ _ _).symm
          _ = 𝟙 (s ⊗ a) ≫ f :=
              congrArg (· ≫ f) (λ_ (s ⊗ a)).inv_hom_id
          _ = f :=
              Category.id_comp f
    Quot.ind fun u =>
      Eq.symm <| Quot.sound ⟨(λ_ u.1).symm, compIdLeg u.2.1, compIdLeg u.2.2⟩
  assoc :=
    let assocLeg : ∀ {s₁ s₂ s₃ a b c d : C.carrier}
        (f₁ : s₁ ⊗ a ⟶ b) (f₂ : s₂ ⊗ b ⟶ c) (f₃ : s₃ ⊗ c ⟶ d),
        ((α_ s₃ s₂ s₁).hom ▷ a) ≫ sInvSCompLeg (sInvSCompLeg f₁ f₂) f₃ =
          sInvSCompLeg f₁ (sInvSCompLeg f₂ f₃) :=
      fun {s₁ s₂ s₃ a b _ _} f₁ f₂ f₃ =>
        calc
          ((α_ s₃ s₂ s₁).hom ▷ a) ≫ (α_ s₃ (s₂ ⊗ s₁) a).hom ≫
              (s₃ ◁ ((α_ s₂ s₁ a).hom ≫ (s₂ ◁ f₁) ≫ f₂)) ≫ f₃
            = ((α_ s₃ s₂ s₁).hom ▷ a) ≫ (α_ s₃ (s₂ ⊗ s₁) a).hom ≫
                ((s₃ ◁ (α_ s₂ s₁ a).hom) ≫ (s₃ ◁ (s₂ ◁ f₁)) ≫ (s₃ ◁ f₂)) ≫ f₃ :=
              congrArg (fun k => ((α_ s₃ s₂ s₁).hom ▷ a) ≫ (α_ s₃ (s₂ ⊗ s₁) a).hom ≫ k ≫ f₃)
                ((whiskerLeft_comp s₃ (α_ s₂ s₁ a).hom _).trans
                  (congrArg _ (whiskerLeft_comp s₃ (s₂ ◁ f₁) f₂)))
          _ = ((α_ s₃ s₂ s₁).hom ▷ a) ≫ (α_ s₃ (s₂ ⊗ s₁) a).hom ≫
                (s₃ ◁ (α_ s₂ s₁ a).hom) ≫ (s₃ ◁ (s₂ ◁ f₁)) ≫ (s₃ ◁ f₂) ≫ f₃ :=
              congrArg _ (congrArg _ ((Category.assoc _ _ _).trans
                (congrArg _ (Category.assoc _ _ _))))
          _ = ((α_ s₃ s₂ s₁).hom ▷ a) ≫
                ((α_ s₃ (s₂ ⊗ s₁) a).hom ≫ (s₃ ◁ (α_ s₂ s₁ a).hom)) ≫
                (s₃ ◁ (s₂ ◁ f₁)) ≫ (s₃ ◁ f₂) ≫ f₃ :=
              congrArg _ (Category.assoc _ _ _).symm
          _ = (((α_ s₃ s₂ s₁).hom ▷ a) ≫ (α_ s₃ (s₂ ⊗ s₁) a).hom ≫ (s₃ ◁ (α_ s₂ s₁ a).hom)) ≫
                (s₃ ◁ (s₂ ◁ f₁)) ≫ (s₃ ◁ f₂) ≫ f₃ :=
              (Category.assoc _ _ _).symm
          _ = ((α_ (s₃ ⊗ s₂) s₁ a).hom ≫ (α_ s₃ s₂ (s₁ ⊗ a)).hom) ≫
                (s₃ ◁ (s₂ ◁ f₁)) ≫ (s₃ ◁ f₂) ≫ f₃ :=
              congrArg (· ≫ _) (MonoidalCategory.pentagon s₃ s₂ s₁ a)
          _ = (α_ (s₃ ⊗ s₂) s₁ a).hom ≫
                ((α_ s₃ s₂ (s₁ ⊗ a)).hom ≫ (s₃ ◁ (s₂ ◁ f₁))) ≫ (s₃ ◁ f₂) ≫ f₃ :=
              (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
          _ = (α_ (s₃ ⊗ s₂) s₁ a).hom ≫
                (((s₃ ⊗ s₂) ◁ f₁) ≫ (α_ s₃ s₂ b).hom) ≫ (s₃ ◁ f₂) ≫ f₃ :=
              congrArg (fun k => (α_ (s₃ ⊗ s₂) s₁ a).hom ≫ k ≫ (s₃ ◁ f₂) ≫ f₃)
                (associator_naturality_right s₃ s₂ f₁).symm
          _ = (α_ (s₃ ⊗ s₂) s₁ a).hom ≫ ((s₃ ⊗ s₂) ◁ f₁) ≫
                (α_ s₃ s₂ b).hom ≫ (s₃ ◁ f₂) ≫ f₃ :=
              congrArg _ (Category.assoc _ _ _)
    Quot.ind fun u => Quot.ind fun v => Quot.ind fun t =>
      Eq.symm <| Quot.sound
        ⟨α_ t.1 v.1 u.1, assocLeg u.2.1 v.2.1 t.2.1, assocLeg u.2.2 v.2.2 t.2.2⟩

/-- Functor `S⁻¹S(F) : S⁻¹S(C) ⥤ S⁻¹S(D)` induced by a strong symmetric monoidal functor `F`. -/
def sInvSMap {C D : SymMonCat} (F : SymMonFunctor C D) : SInvS C ⥤ SInvS D where
  obj x := (F.toFunctor.obj x.1, F.toFunctor.obj x.2)
  map := fun {x _} =>
    let relLeg : ∀ {s s' a b : C.carrier} (e : s ≅ s')
        (f : s ⊗ a ⟶ b) (f' : s' ⊗ a ⟶ b), (e.hom ▷ a) ≫ f' = f →
        (F.toFunctor.map e.hom ▷ F.toFunctor.obj a) ≫
            (Functor.LaxMonoidal.μ F.toFunctor s' a ≫ F.toFunctor.map f') =
          Functor.LaxMonoidal.μ F.toFunctor s a ≫ F.toFunctor.map f :=
      fun {s s' a _} e f f' h =>
        calc
          (F.toFunctor.map e.hom ▷ F.toFunctor.obj a) ≫
              (Functor.LaxMonoidal.μ F.toFunctor s' a ≫ F.toFunctor.map f')
            = ((F.toFunctor.map e.hom ▷ F.toFunctor.obj a) ≫
                Functor.LaxMonoidal.μ F.toFunctor s' a) ≫ F.toFunctor.map f' :=
              (Category.assoc _ _ _).symm
          _ = (Functor.LaxMonoidal.μ F.toFunctor s a ≫ F.toFunctor.map (e.hom ▷ a)) ≫
                F.toFunctor.map f' :=
              congrArg (· ≫ _) (Functor.LaxMonoidal.μ_natural_left F.toFunctor e.hom a)
          _ = Functor.LaxMonoidal.μ F.toFunctor s a ≫
                (F.toFunctor.map (e.hom ▷ a) ≫ F.toFunctor.map f') :=
              Category.assoc _ _ _
          _ = Functor.LaxMonoidal.μ F.toFunctor s a ≫ F.toFunctor.map ((e.hom ▷ a) ≫ f') :=
              congrArg _ (F.toFunctor.map_comp _ _).symm
          _ = Functor.LaxMonoidal.μ F.toFunctor s a ≫ F.toFunctor.map f :=
              congrArg (fun k => Functor.LaxMonoidal.μ F.toFunctor s a ≫ F.toFunctor.map k) h
    Quot.lift
      (fun u => Quot.mk _
        ⟨F.toFunctor.obj u.1,
          Functor.LaxMonoidal.μ F.toFunctor u.1 x.1 ≫ F.toFunctor.map u.2.1,
          Functor.LaxMonoidal.μ F.toFunctor u.1 x.2 ≫ F.toFunctor.map u.2.2⟩)
      (fun u₁ u₂ ⟨e, h₁, h₂⟩ => Quot.sound
        ⟨F.toFunctor.mapIso e,
          relLeg e u₁.2.1 u₂.2.1 h₁,
          relLeg e u₁.2.2 u₂.2.2 h₂⟩)
  map_id x := Eq.symm <| Quot.sound
    ⟨Functor.Monoidal.εIso F.toFunctor,
      (Functor.LaxMonoidal.left_unitality F.toFunctor x.1).symm,
      (Functor.LaxMonoidal.left_unitality F.toFunctor x.2).symm⟩
  map_comp :=
    let compLeg : ∀ {s₁ s₂ a b c : C.carrier} (f₁ : s₁ ⊗ a ⟶ b) (f₂ : s₂ ⊗ b ⟶ c),
        (Functor.LaxMonoidal.μ F.toFunctor s₂ s₁ ▷ F.toFunctor.obj a) ≫
            (Functor.LaxMonoidal.μ F.toFunctor (s₂ ⊗ s₁) a ≫
              F.toFunctor.map (sInvSCompLeg f₁ f₂)) =
          sInvSCompLeg
            (Functor.LaxMonoidal.μ F.toFunctor s₁ a ≫ F.toFunctor.map f₁)
            (Functor.LaxMonoidal.μ F.toFunctor s₂ b ≫ F.toFunctor.map f₂) :=
      fun {s₁ s₂ a b _} f₁ f₂ =>
        calc
          (Functor.LaxMonoidal.μ F.toFunctor s₂ s₁ ▷ F.toFunctor.obj a) ≫
              (Functor.LaxMonoidal.μ F.toFunctor (s₂ ⊗ s₁) a ≫
                F.toFunctor.map ((α_ s₂ s₁ a).hom ≫ (s₂ ◁ f₁) ≫ f₂))
            = (Functor.LaxMonoidal.μ F.toFunctor s₂ s₁ ▷ F.toFunctor.obj a) ≫
                Functor.LaxMonoidal.μ F.toFunctor (s₂ ⊗ s₁) a ≫
                F.toFunctor.map (α_ s₂ s₁ a).hom ≫
                F.toFunctor.map (s₂ ◁ f₁) ≫ F.toFunctor.map f₂ :=
              congrArg (fun k =>
                (Functor.LaxMonoidal.μ F.toFunctor s₂ s₁ ▷ F.toFunctor.obj a) ≫
                  Functor.LaxMonoidal.μ F.toFunctor (s₂ ⊗ s₁) a ≫ k)
                ((F.toFunctor.map_comp _ _).trans (congrArg _ (F.toFunctor.map_comp _ _)))
          _ = (Functor.LaxMonoidal.μ F.toFunctor s₂ s₁ ▷ F.toFunctor.obj a) ≫
                (Functor.LaxMonoidal.μ F.toFunctor (s₂ ⊗ s₁) a ≫
                  F.toFunctor.map (α_ s₂ s₁ a).hom) ≫
                F.toFunctor.map (s₂ ◁ f₁) ≫ F.toFunctor.map f₂ :=
              congrArg _ (Category.assoc _ _ _).symm
          _ = ((Functor.LaxMonoidal.μ F.toFunctor s₂ s₁ ▷ F.toFunctor.obj a) ≫
                Functor.LaxMonoidal.μ F.toFunctor (s₂ ⊗ s₁) a ≫
                F.toFunctor.map (α_ s₂ s₁ a).hom) ≫
                F.toFunctor.map (s₂ ◁ f₁) ≫ F.toFunctor.map f₂ :=
              (Category.assoc _ _ _).symm
          _ = ((α_ (F.toFunctor.obj s₂) (F.toFunctor.obj s₁) (F.toFunctor.obj a)).hom ≫
                (F.toFunctor.obj s₂ ◁ Functor.LaxMonoidal.μ F.toFunctor s₁ a) ≫
                Functor.LaxMonoidal.μ F.toFunctor s₂ (s₁ ⊗ a)) ≫
                F.toFunctor.map (s₂ ◁ f₁) ≫ F.toFunctor.map f₂ :=
              congrArg (· ≫ _) (Functor.LaxMonoidal.associativity F.toFunctor s₂ s₁ a)
          _ = (α_ (F.toFunctor.obj s₂) (F.toFunctor.obj s₁) (F.toFunctor.obj a)).hom ≫
                (F.toFunctor.obj s₂ ◁ Functor.LaxMonoidal.μ F.toFunctor s₁ a) ≫
                (Functor.LaxMonoidal.μ F.toFunctor s₂ (s₁ ⊗ a) ≫ F.toFunctor.map (s₂ ◁ f₁)) ≫
                F.toFunctor.map f₂ :=
              (Category.assoc _ _ _).trans <|
                congrArg _ ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm))
          _ = (α_ (F.toFunctor.obj s₂) (F.toFunctor.obj s₁) (F.toFunctor.obj a)).hom ≫
                (F.toFunctor.obj s₂ ◁ Functor.LaxMonoidal.μ F.toFunctor s₁ a) ≫
                ((F.toFunctor.obj s₂ ◁ F.toFunctor.map f₁) ≫
                  Functor.LaxMonoidal.μ F.toFunctor s₂ b) ≫
                F.toFunctor.map f₂ :=
              congrArg (fun k =>
                (α_ (F.toFunctor.obj s₂) (F.toFunctor.obj s₁) (F.toFunctor.obj a)).hom ≫
                  (F.toFunctor.obj s₂ ◁ Functor.LaxMonoidal.μ F.toFunctor s₁ a) ≫
                  k ≫ F.toFunctor.map f₂)
                (Functor.LaxMonoidal.μ_natural_right F.toFunctor s₂ f₁).symm
          _ = (α_ (F.toFunctor.obj s₂) (F.toFunctor.obj s₁) (F.toFunctor.obj a)).hom ≫
                ((F.toFunctor.obj s₂ ◁ Functor.LaxMonoidal.μ F.toFunctor s₁ a) ≫
                  (F.toFunctor.obj s₂ ◁ F.toFunctor.map f₁)) ≫
                Functor.LaxMonoidal.μ F.toFunctor s₂ b ≫ F.toFunctor.map f₂ :=
              congrArg _ <|
                (congrArg _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
          _ = (α_ (F.toFunctor.obj s₂) (F.toFunctor.obj s₁) (F.toFunctor.obj a)).hom ≫
                (F.toFunctor.obj s₂ ◁
                  (Functor.LaxMonoidal.μ F.toFunctor s₁ a ≫ F.toFunctor.map f₁)) ≫
                Functor.LaxMonoidal.μ F.toFunctor s₂ b ≫ F.toFunctor.map f₂ :=
              congrArg _ (congrArg (· ≫ _) (whiskerLeft_comp _ _ _).symm)
    Quot.ind fun u => Quot.ind fun v =>
      Eq.symm <| Quot.sound
        ⟨Functor.Monoidal.μIso F.toFunctor v.1 u.1,
          compLeg u.2.1 v.2.1,
          compLeg u.2.2 v.2.2⟩

/-- Identifying relation defining Milnor geometric realization of a simplicial space. -/
inductive GeomRealRel (Y : SimplicialObject TopCat.{0}) :
    (Σ n : SimplexCategoryᵒᵖ, Y.obj n × stdSimplex ℝ (Fin (n.unop.len + 1))) →
    (Σ n : SimplexCategoryᵒᵖ, Y.obj n × stdSimplex ℝ (Fin (n.unop.len + 1))) → Prop
  | mk {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (y : Y.obj m)
      (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
      GeomRealRel Y ⟨n, (Y.map f y, t)⟩ ⟨m, (y, stdSimplex.map f.unop t)⟩

/-- Milnor geometric realization `|Y|` of a simplicial topological space `Y`. -/
def GeomReal (Y : SimplicialObject TopCat.{0}) : Type :=
  Quot (GeomRealRel Y)

noncomputable instance instTopologicalSpaceGeomReal (Y : SimplicialObject TopCat.{0}) :
    TopologicalSpace (GeomReal Y) :=
  instTopologicalSpaceQuot

/-- Continuous map `|α| : |Y| → |Z|` induced by a morphism `α : Y ⟶ Z` of simplicial spaces. -/
noncomputable def geomRealMap {Y Z : SimplicialObject TopCat.{0}} (α : Y ⟶ Z) :
    C(GeomReal Y, GeomReal Z) where
  toFun := Quot.lift
    (fun p => Quot.mk (GeomRealRel Z) ⟨p.1, (α.app p.1 p.2.1, p.2.2)⟩)
    (fun _ _ h => match h with
      | GeomRealRel.mk f y t =>
        (congrArg (fun z => Quot.mk (GeomRealRel Z) ⟨_, (z, t)⟩)
          (ConcreteCategory.congr_hom (α.naturality f) y)).trans
        (Quot.sound (GeomRealRel.mk f (α.app _ y) t)))
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun n =>
    continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
      (α.app n).hom.continuous.prodMap continuous_id

/-- Geometric realization `|N(C)|` of the nerve of a small category `C`. -/
def nerveTop (C : Type) [SmallCategory C] : Type :=
  GeomReal (nerve C ⋙ TopCat.discrete)

noncomputable instance instTopologicalSpaceNerveTop (C : Type) [SmallCategory C] :
    TopologicalSpace (nerveTop C) :=
  instTopologicalSpaceGeomReal _

/-- Algebraic K-theory space `K(C) = |N(C⁻¹ C)|` of a small symmetric monoidal category `C`. -/
def KSpaceObj (C : SymMonCat) : Type :=
  nerveTop (SInvS C)

noncomputable instance instTopologicalSpaceKSpaceObj (C : SymMonCat) :
    TopologicalSpace (KSpaceObj C) :=
  instTopologicalSpaceNerveTop (SInvS C)

/-- Continuous map `K(F) : K(C) → K(D)` induced by a strong symmetric monoidal functor `F`. -/
noncomputable def kSpaceMap {C D : SymMonCat} (F : SymMonFunctor C D) :
    C(KSpaceObj C, KSpaceObj D) :=
  geomRealMap (Functor.whiskerRight (nerveMap (sInvSMap F)) TopCat.discrete)

/-- The simplicial topological space `d ↦ K(X_d)`. -/
noncomputable def kSpaceSimplicial (X : SimplicialSymMonCat) : SimplicialObject TopCat.{0} where
  obj d := TopCat.of (KSpaceObj (X.obj d))
  map f := TopCat.ofHom (kSpaceMap (X.map f))
  map_id d :=
    let hid : sInvSMap (SymMonFunctor.id (X.obj d)) = 𝟭 (SInvS (X.obj d)) :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun x y f =>
        Quot.inductionOn f fun (u : SInvSPreHom x y) =>
          let p₁ : SInvSPreHom x y :=
            ⟨u.1,
              Functor.LaxMonoidal.μ (SymMonFunctor.id (X.obj d)).toFunctor u.1 x.1 ≫ u.2.1,
              Functor.LaxMonoidal.μ (SymMonFunctor.id (X.obj d)).toFunctor u.1 x.2 ≫ u.2.2⟩
          let hp : p₁ = u :=
            Sigma.ext rfl (heq_of_eq (Prod.ext (Category.id_comp u.2.1) (Category.id_comp u.2.2)))
          let rhs : x ⟶ y := Quot.mk (SInvSRel x y) u
          (congrArg (Quot.mk (SInvSRel x y)) hp).trans
            ((Category.id_comp rhs).symm.trans (congrArg _ (Category.comp_id rhs).symm))
    TopCat.ext fun x => Quot.inductionOn x fun p =>
      congrArg (Quot.mk _) <| Sigma.ext rfl <| heq_of_eq <|
        Prod.ext
          ((congrArg (fun G : SymMonFunctor (X.obj d) (X.obj d) =>
              ((sInvSMap G).mapComposableArrows p.1.unop.len).obj p.2.1) (X.map_id d)).trans <|
            congrArg (fun G : SInvS (X.obj d) ⥤ SInvS (X.obj d) =>
              (G.mapComposableArrows p.1.unop.len).obj p.2.1) hid)
          rfl
  map_comp {m _ _} f g :=
    let F := (X.map f).toFunctor
    let G := (X.map g).toFunctor
    let hcomp : sInvSMap ((X.map f).comp (X.map g)) =
        sInvSMap (X.map f) ⋙ sInvSMap (X.map g) :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun x y h =>
        Quot.inductionOn h fun (u : SInvSPreHom x y) =>
          let leg : ∀ {a b : (X.obj m).carrier} (r : u.1 ⊗ a ⟶ b),
              Functor.LaxMonoidal.μ ((X.map f).comp (X.map g)).toFunctor u.1 a ≫
                  ((X.map f).comp (X.map g)).toFunctor.map r =
                Functor.LaxMonoidal.μ G (F.obj u.1) (F.obj a) ≫
                  G.map (Functor.LaxMonoidal.μ F u.1 a ≫ F.map r) :=
            fun {a _} r =>
              (Category.assoc (Functor.LaxMonoidal.μ G (F.obj u.1) (F.obj a))
                (G.map (Functor.LaxMonoidal.μ F u.1 a)) (G.map (F.map r))).trans
                (congrArg _ (G.map_comp (Functor.LaxMonoidal.μ F u.1 a) (F.map r)).symm)
          let p₁ : SInvSPreHom ((sInvSMap ((X.map f).comp (X.map g))).obj x)
              ((sInvSMap ((X.map f).comp (X.map g))).obj y) :=
            ⟨G.obj (F.obj u.1),
              Functor.LaxMonoidal.μ ((X.map f).comp (X.map g)).toFunctor u.1 x.1 ≫
                G.map (F.map u.2.1),
              Functor.LaxMonoidal.μ ((X.map f).comp (X.map g)).toFunctor u.1 x.2 ≫
                G.map (F.map u.2.2)⟩
          let p₂ : SInvSPreHom ((sInvSMap (X.map f) ⋙ sInvSMap (X.map g)).obj x)
              ((sInvSMap (X.map f) ⋙ sInvSMap (X.map g)).obj y) :=
            ⟨G.obj (F.obj u.1),
              Functor.LaxMonoidal.μ G (F.obj u.1) (F.obj x.1) ≫
                G.map (Functor.LaxMonoidal.μ F u.1 x.1 ≫ F.map u.2.1),
              Functor.LaxMonoidal.μ G (F.obj u.1) (F.obj x.2) ≫
                G.map (Functor.LaxMonoidal.μ F u.1 x.2 ≫ F.map u.2.2)⟩
          let hp : p₁ = p₂ :=
            Sigma.ext rfl (heq_of_eq (Prod.ext (leg u.2.1) (leg u.2.2)))
          let rhs : ((sInvSMap (X.map f) ⋙ sInvSMap (X.map g)).obj x) ⟶
              ((sInvSMap (X.map f) ⋙ sInvSMap (X.map g)).obj y) :=
            Quot.mk (SInvSRel _ _) p₂
          (congrArg (Quot.mk (SInvSRel _ _)) hp).trans
            ((Category.id_comp rhs).symm.trans (congrArg _ (Category.comp_id rhs).symm))
    TopCat.ext fun x => Quot.inductionOn x fun p =>
      congrArg (Quot.mk _) <| Sigma.ext rfl <| heq_of_eq <|
        Prod.ext
          ((congrArg (fun G => ((sInvSMap G).mapComposableArrows p.1.unop.len).obj p.2.1)
              (X.map_comp f g)).trans <|
            congrArg (fun G => (G.mapComposableArrows p.1.unop.len).obj p.2.1) hcomp)
          rfl

/-- Total K-theory space `K(X) = |d ↦ K(X_d)|` of a simplicial symmetric monoidal category `X`. -/
noncomputable def KSpace (X : SimplicialSymMonCat) : Type :=
  GeomReal (kSpaceSimplicial X)

noncomputable instance instTopologicalSpaceKSpace (X : SimplicialSymMonCat) :
    TopologicalSpace (KSpace X) :=
  instTopologicalSpaceGeomReal (kSpaceSimplicial X)

/-- Discrete `K_0(C) = π_0(K(C))`, the path-components of `K(C)`. -/
def K0Obj (C : SymMonCat) : Type :=
  Quot (fun x y : KSpaceObj C => Joined x y)

/-- Induced map `K_0(F) : K_0(C) → K_0(D)`. -/
noncomputable def k0Map {C D : SymMonCat} (F : SymMonFunctor C D) : K0Obj C → K0Obj D :=
  Quot.lift
    (fun x => Quot.mk _ (kSpaceMap F x))
    (fun _ _ h =>
      Quot.sound (Nonempty.map (fun (p : Path _ _) => p.map (kSpaceMap F).continuous) h))

/-- The discrete simplicial space `d ↦ K_0(X_d)`. -/
noncomputable def k0Simplicial (X : SimplicialSymMonCat) : SimplicialObject TopCat.{0} where
  obj d := TopCat.discrete.obj (K0Obj (X.obj d))
  map f := TopCat.discrete.map (TypeCat.ofHom (k0Map (X.map f)))
  map_id d := TopCat.ext fun c => Quot.inductionOn c fun x =>
    congrArg (Quot.mk (fun a b : KSpaceObj (X.obj d) => Joined a b))
      (congrArg (fun (h : TopCat.of (KSpaceObj (X.obj d)) ⟶ TopCat.of (KSpaceObj (X.obj d))) =>
        h.hom x) ((kSpaceSimplicial X).map_id d))
  map_comp {_ _ k} f g := TopCat.ext fun c => Quot.inductionOn c fun x =>
    congrArg (Quot.mk (fun a b : KSpaceObj (X.obj k) => Joined a b))
      (let e : (kSpaceSimplicial X).map (f ≫ g) =
          (kSpaceSimplicial X).map f ≫ (kSpaceSimplicial X).map g :=
        (kSpaceSimplicial X).map_comp f g
      (congrArg (fun h => h.hom x) e))

/-- Geometric realization `|d ↦ K_0(X_d)|` of the levelwise `K_0` simplicial set. -/
noncomputable def K0Realization (X : SimplicialSymMonCat) : Type :=
  GeomReal (k0Simplicial X)

noncomputable instance instTopologicalSpaceK0Realization (X : SimplicialSymMonCat) :
    TopologicalSpace (K0Realization X) :=
  instTopologicalSpaceGeomReal (k0Simplicial X)

/-- Standard Quillen hypotheses on a symmetric monoidal category `C`: every morphism is an
isomorphism (`C` is a groupoid) and left translations are faithful. -/
def IsQuillenGroupoid (C : SymMonCat) : Prop :=
  (∀ {a b : C.carrier} (f : a ⟶ b), IsIso f) ∧
  (∀ (s t : C.carrier) (f g : t ⟶ t), (s ◁ f) = (s ◁ g) → f = g)

/-- Cofinality modulo simplicial identities: for every `n : ℕ` and `x₁ ∈ X_n`, there exist
`x₂ ∈ X_n`, `y ∈ A_0`, an `(n + 1)`-simplex `z ∈ X_{n + 1}`, and a face index `i : Fin (n + 2)`
whose `i`-th face is isomorphic to `x₁ ⊗ x₂` and whose opposing vertex is isomorphic to `F_0 y`. -/
def CofinalModSimplicial (X A : SimplicialSymMonCat) (F : SimplicialSymMonFunctor A X) : Prop :=
  ∀ (n : ℕ) (x₁ : (X.obj (op ⦋n⦌)).carrier),
    ∃ (x₂ : (X.obj (op ⦋n⦌)).carrier)
      (y : (A.obj (op ⦋0⦌)).carrier)
      (z : (X.obj (op ⦋n + 1⦌)).carrier)
      (i : Fin (n + 2)),
      Nonempty ((X.map (SimplexCategory.δ i).op).toFunctor.obj z ≅ x₁ ⊗ x₂) ∧
      Nonempty
        ((X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op).toFunctor.obj z ≅
          (F.app (op ⦋0⦌)).toFunctor.obj y)

/-- Induced map on higher homotopy groups `π_{n+1}(Y, y) → π_{n+1}(Z, f y)`. -/
def homotopyGroupMap {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (n : ℕ) (y : Y) :
    HomotopyGroup (Fin (n + 1)) Y y → HomotopyGroup (Fin (n + 1)) Z (f y) :=
  Quotient.map'
    (fun g : GenLoop (Fin (n + 1)) Y y =>
      ⟨f.comp g.1, fun t ht => congrArg f (g.2 t ht)⟩)
    (fun _ _ h => Nonempty.map
      (fun H =>
        { toContinuousMap := f.comp H.toContinuousMap
          map_zero_left := fun t => congrArg f (H.map_zero_left t)
          map_one_left := fun t => congrArg f (H.map_one_left t)
          prop' := fun s t ht => congrArg f (H.prop' s t ht) }) h)

/-- A continuous map `f : Y → Z` is a weak homotopy equivalence if it induces bijections on `π_0`
and on all homotopy groups `π_{n+1}(Y, y) → π_{n+1}(Z, f y)`. -/
def IsWeakHomotopyEquiv {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) : Prop :=
  Function.Bijective
    (Quot.lift (fun y : Y => Quot.mk (fun z₁ z₂ : Z => Joined z₁ z₂) (f y))
      (fun _ _ h => Quot.sound (Nonempty.map (fun (p : Path _ _) => p.map f.continuous) h))) ∧
  ∀ (n : ℕ) (y : Y), Function.Bijective (homotopyGroupMap f n y)

/-- Main statement (MathOverflow 106451): if `F : A → X` is a simplicial family of full strong
symmetric monoidal functors from levelwise contractible categories `A_d` into a simplicial
symmetric monoidal groupoid `X` with faithful translations, and `F` is cofinal modulo simplicial
identities, then `K(X)` is weakly homotopy equivalent to `|d ↦ K_0(X_d)|`. -/
theorem main :
    ∀ (X A : SimplicialSymMonCat) (F : SimplicialSymMonFunctor A X),
      (∀ d, IsQuillenGroupoid (X.obj d)) →
      (∀ d, (F.app d).toFunctor.Full) →
      (∀ d, ContractibleSpace (nerveTop (A.obj d).carrier)) →
      CofinalModSimplicial X A F →
      ∃ f : C(KSpace X, K0Realization X), IsWeakHomotopyEquiv f := by
  sorry

end OMA.S_mo_106451
