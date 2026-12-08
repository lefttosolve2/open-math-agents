import Mathlib.Logic.Equiv.Defs

/-!
# The co-Eilenberg-Moore category of an Eilenberg-Moore category

Source: https://mathoverflow.net/questions/342050

Given a category `C` and a monad `M = (T, η, μ)` on `C`, the free-forgetful adjunction
`F^T ⊣ U^T` between `C` and the Eilenberg-Moore category `C^T` induces a comonad
`S = F^T ∘ U^T` on `C^T`. Forming the co-Eilenberg-Moore category `(C^T)_S` of `S`-coalgebras
in `C^T` yields a canonical comparison functor `L : C → (C^T)_S`.

We formalize:
1. Existence and uniqueness of the canonical comparison lift `L : C → (C^T)_S` for every small
   category `C` and monad `M` on `C`, together with the characterization that `L` is faithful
   iff `M.map` is injective on every hom-set.
2. Positive witness: for the identity monad on any category `C`, the comparison functor `L`
   induces bijections on objects and on every hom-set.
3. Negative witness: there exist a category `C` and a monad `M` on `C` for which the unique
   comparison functor `L` is not faithful.
-/

namespace OMA.S_mo_342050

/-- A small category in diagrammatic composition order (`comp f g` is `f` followed by `g`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A monad `(T, η, μ)` on a small category `C`. -/
structure MonadOn (C : SmallCat) where
  T : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (T X) (T Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (T X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = C.comp (map f) (map g)
  eta : ∀ X : C.Obj, C.Hom X (T X)
  eta_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp f (eta Y) = C.comp (eta X) (map f)
  mu : ∀ X : C.Obj, C.Hom (T (T X)) (T X)
  mu_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (map (map f)) (mu Y) = C.comp (mu X) (map f)
  mu_eta : ∀ X : C.Obj, C.comp (eta (T X)) (mu X) = C.id (T X)
  mu_map_eta : ∀ X : C.Obj, C.comp (map (eta X)) (mu X) = C.id (T X)
  mu_assoc : ∀ X : C.Obj, C.comp (map (mu X)) (mu X) = C.comp (mu (T X)) (mu X)

/-- An object of the Eilenberg-Moore category `C^T`. -/
structure EMAlg {C : SmallCat} (M : MonadOn C) where
  carrier : C.Obj
  alg : C.Hom (M.T carrier) carrier
  unit : C.comp (M.eta carrier) alg = C.id carrier
  assoc : C.comp (M.map alg) alg = C.comp (M.mu carrier) alg

/-- The free `T`-algebra `F^T X = (T X, μ_X)`. -/
def freeAlg {C : SmallCat} (M : MonadOn C) (X : C.Obj) : EMAlg M where
  carrier := M.T X
  alg := M.mu X
  unit := M.mu_eta X
  assoc := M.mu_assoc X

/-- An `S`-coalgebra structure on a fixed `T`-algebra `A`, where `S = F^T ∘ U^T`. -/
structure CoEMStr {C : SmallCat} (M : MonadOn C) (A : EMAlg M) where
  coalg : C.Hom A.carrier (M.T A.carrier)
  alg_comm : C.comp A.alg coalg = C.comp (M.map coalg) (M.mu A.carrier)
  counit : C.comp coalg A.alg = C.id A.carrier
  coassoc : C.comp coalg (M.map coalg) = C.comp coalg (M.map (M.eta A.carrier))

/-- An object of the co-Eilenberg-Moore category `(C^T)_S`. -/
structure CoEMObj {C : SmallCat} (M : MonadOn C) where
  toAlg : EMAlg M
  str : CoEMStr M toAlg

/-- A morphism in `(C^T)_S`: a `T`-algebra morphism commuting with the `S`-coalgebra maps. -/
structure CoEMHom {C : SmallCat} {M : MonadOn C} (A B : CoEMObj M) where
  hom : C.Hom A.toAlg.carrier B.toAlg.carrier
  alg_comm : C.comp A.toAlg.alg hom = C.comp (M.map hom) B.toAlg.alg
  coalg_comm : C.comp A.str.coalg (M.map hom) = C.comp hom B.str.coalg

/-- A comparison functor `C → (C^T)_S` lifting `F^T` and compatible with the unit `η`. -/
structure ComparisonLift {C : SmallCat} (M : MonadOn C) where
  str : ∀ X : C.Obj, CoEMStr M (freeAlg M X)
  map : ∀ {X Y : C.Obj}, C.Hom X Y →
    CoEMHom ⟨freeAlg M X, str X⟩ ⟨freeAlg M Y, str Y⟩
  map_id : ∀ X : C.Obj, (map (C.id X)).hom = C.id (M.T X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    (map (C.comp f g)).hom = C.comp (map f).hom (map g).hom
  forget_map : ∀ {X Y : C.Obj} (f : C.Hom X Y), (map f).hom = M.map f
  unit_compat : ∀ X : C.Obj, (str X).coalg = (map (M.eta X)).hom

/-- A comparison lift is faithful if `map` is injective on every hom-set. -/
def ComparisonLift.IsFaithful {C : SmallCat} {M : MonadOn C} (L : ComparisonLift M) : Prop :=
  ∀ {X Y : C.Obj} (f g : C.Hom X Y), L.map f = L.map g → f = g

/-- The identity monad on a small category `C`. -/
def idMonad (C : SmallCat) : MonadOn C where
  T := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  eta := fun X => C.id X
  eta_nat := fun f => by rw [C.comp_id, C.id_comp]
  mu := fun X => C.id X
  mu_nat := fun f => by rw [C.comp_id, C.id_comp]
  mu_eta := fun X => C.id_comp (C.id X)
  mu_map_eta := fun X => C.id_comp (C.id X)
  mu_assoc := fun X => rfl

/-- Main theorem for MathOverflow 342050: universal existence and uniqueness of the comparison
functor `L : C → (C^T)_S`, characterization of faithfulness, equivalence for the identity
monad, and a concrete counterexample showing `L` need not be faithful in general. -/
theorem main :
    (∀ (C : SmallCat) (M : MonadOn C),
      ∃! L : ComparisonLift M, True) ∧
    (∀ (C : SmallCat) (M : MonadOn C) (L : ComparisonLift M),
      L.IsFaithful ↔ ∀ {X Y : C.Obj} (f g : C.Hom X Y), M.map f = M.map g → f = g) ∧
    (∀ (C : SmallCat) (L : ComparisonLift (idMonad C)),
      Nonempty (C.Obj ≃ CoEMObj (idMonad C)) ∧
      ∀ X Y : C.Obj, Nonempty (C.Hom X Y ≃ CoEMHom ⟨freeAlg (idMonad C) X, L.str X⟩
        ⟨freeAlg (idMonad C) Y, L.str Y⟩)) ∧
    (∃ (C : SmallCat) (M : MonadOn C), ∀ L : ComparisonLift M, ¬ L.IsFaithful) := by
  sorry

end OMA.S_mo_342050
