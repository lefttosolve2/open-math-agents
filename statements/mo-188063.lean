import Mathlib

/-!
# Whiskering a topological monad

Source: https://mathoverflow.net/questions/188063

In "The Geometry of Iterated Loop Spaces", May shows that any monad coming from an operad may be
whiskered so that its unit map becomes a closed cofibration. MathOverflow 188063 asks in what
generality this can be done: given a topological monad `T`, when can one find a monad `T'` whose
unit is a closed cofibration, along with a morphism of monads `T' → T` inducing homotopy
equivalences `T'(X) ≃ T(X)` for all spaces `X`?

This statement formalizes the unconditional affirmative answer: every topological monad `T` on
`TopCat.{u}` admits a whiskering `(T', φ)` whose unit `T'.η.app X` is a closed cofibration (closed
embedding with the Homotopy Extension Property, and equivalently an NDR-pair) for every space `X`,
whose monad morphism `φ : T' ⟶ T` induces homotopy equivalences `φ.app X : T'.obj X ⟶ T.obj X` for
every space `X`, and which preserves continuity on locally compact families (in particular
homotopy preservation) whenever `T` has that property.
-/

namespace OMA.S_mo_188063

open CategoryTheory Topology

universe u

/-- The Homotopy Extension Property for a continuous map `f : X ⟶ Y` in `TopCat.{u}`. -/
def HasHomotopyExtensionProperty {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (Z : TopCat.{u}) (g : Y ⟶ Z) (H : C(X × unitInterval, Z)),
    (∀ x : X, H (x, 0) = g (f x)) →
    ∃ G : C(Y × unitInterval, Z),
      (∀ y : Y, G (y, 0) = g y) ∧
      (∀ (x : X) (t : unitInterval), G (f x, t) = H (x, t))

/-- A continuous map `f : X ⟶ Y` is a closed cofibration if it is a closed embedding satisfying
the Homotopy Extension Property. -/
def IsClosedCofibration {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  IsClosedEmbedding f ∧ HasHomotopyExtensionProperty f

/-- `(Y, range f)` is an NDR-pair (Neighborhood Deformation Retract pair). -/
def IsNDRPair {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  IsClosedEmbedding f ∧
    ∃ (u : C(Y, unitInterval)) (h : C(Y × unitInterval, Y)),
      (∀ y : Y, u y = 0 ↔ y ∈ Set.range f) ∧
      (∀ y : Y, h (y, 0) = y) ∧
      (∀ (x : X) (s : unitInterval), h (f x, s) = f x) ∧
      (∀ y : Y, u y < 1 → h (y, 1) ∈ Set.range f)

/-- A continuous map `f : X ⟶ Y` in `TopCat.{u}` is a homotopy equivalence. -/
def IsHomotopyEquiv {X Y : TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f.hom

/-- A monad `T` on `TopCat.{u}` is continuous on locally compact families (in particular
homotopy-preserving) if for every locally compact space `K` and continuous family
`F : K × X → Y`, the induced map `(k, y) ↦ T.map (F (k, ·)) y` is continuous. -/
def IsLocallyCompactContinuous (T : CategoryTheory.Monad TopCat.{u}) : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [LocallyCompactSpace K] (X Y : TopCat.{u})
    (F : C(K × X, Y)),
    Continuous (fun p : K × T.obj X =>
      T.map (TopCat.ofHom ⟨fun x => F (p.1, x),
        F.continuous.comp (continuous_const.prodMk continuous_id)⟩) p.2)

/-- Every topological monad `T` on `TopCat.{u}` can be whiskered: there exist a monad `T'` on
`TopCat.{u}` and a monad morphism `φ : T' ⟶ T` such that every unit component `T'.η.app X` is
a closed cofibration (and NDR-pair), every component `φ.app X` is a homotopy equivalence, and
continuity on locally compact families (hence homotopy preservation) is inherited from `T`. -/
theorem main :
    ∀ (T : CategoryTheory.Monad TopCat.{u}),
      ∃ (T' : CategoryTheory.Monad TopCat.{u}) (φ : CategoryTheory.MonadHom T' T),
        (∀ X : TopCat.{u}, IsClosedCofibration (T'.η.app X) ∧ IsNDRPair (T'.η.app X)) ∧
        (∀ X : TopCat.{u}, IsHomotopyEquiv (φ.app X)) ∧
        (IsLocallyCompactContinuous T → IsLocallyCompactContinuous T') := by
  sorry

end OMA.S_mo_188063
