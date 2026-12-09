import Mathlib

/-!
# Isomorphic free groups have bijective generating sets (constructive necessity of LEM)

Source: https://mathoverflow.net/questions/359195

Classically, `FreeGroup X ≃* FreeGroup Y` implies `X ≃ Y`. MathOverflow 359195 asks how true this
statement is constructively, and in particular whether the Law of Excluded Middle (and choice) are
necessary to prove it.

We formalize the constructive/Kripke semantics over an arbitrary poset `P` (the Grothendieck
presheaf topos `Set^P`, whose internal logic is intuitionistic higher-order logic, and whose free
group object on a presheaf `X` is computed pointwise as `p ↦ FreeGroup (X.obj p)`). The internal
Law of Excluded Middle (`ToposSatisfiesLEM P`, Booleanness of the Heyting algebra of upward-closed
truth values of `P`) is shown to be equivalent to each of:
1. the global free-group rank principle `FreeGroupRankPrinciple P` (`F(X) ≅ F(Y) → X ≅ Y`),
2. its restriction `FiniteFreeGroupRankPrinciple P` to presheaves with finite stalks (isolating
   Excluded Middle completely from infinite Choice), and
3. its internal Kripke validity `InternalFreeGroupRankPrinciple P` across all upper cones `p₀↑`.

Thus Excluded Middle is strictly necessary (and, over presheaf toposes, equivalent) for isomorphic
free groups to have bijective generating sets, even for finite-stalk objects.
-/

namespace OMA.S_mo_359195

/-- A covariant presheaf (Kripke model of a set) over a poset `P`. -/
structure Presheaf (P : Type) [PartialOrder P] where
  /-- Stalk at each stage `p : P`. -/
  obj : P → Type
  /-- Transition map along `p ≤ q`. -/
  map : ∀ ⦃p q : P⦄, p ≤ q → obj p → obj q
  /-- Identity law. -/
  map_id : ∀ (p : P) (x : obj p), map le_rfl x = x
  /-- Composition law. -/
  map_comp : ∀ ⦃p q r : P⦄ (hpq : p ≤ q) (hqr : q ≤ r) (x : obj p),
    map hqr (map hpq x) = map (hpq.trans hqr) x

/-- Global isomorphism of presheaves in the topos `Set^P`. -/
structure PresheafIso {P : Type} [PartialOrder P] (X Y : Presheaf P) where
  /-- Componentwise bijection at each stage. -/
  equiv : ∀ p : P, X.obj p ≃ Y.obj p
  /-- Naturality with respect to transition maps. -/
  natural : ∀ ⦃p q : P⦄ (h : p ≤ q) (x : X.obj p),
    equiv q (X.map h x) = Y.map h (equiv p x)

/-- Global isomorphism of free group objects `F(X) ≅ F(Y)` in the presheaf topos `Set^P`. -/
structure FreeGroupPresheafIso {P : Type} [PartialOrder P] (X Y : Presheaf P) where
  /-- Componentwise group isomorphism `FreeGroup (X.obj p) ≃* FreeGroup (Y.obj p)`. -/
  equiv : ∀ p : P, FreeGroup (X.obj p) ≃* FreeGroup (Y.obj p)
  /-- Naturality with respect to induced free group transition homomorphisms. -/
  natural : ∀ ⦃p q : P⦄ (h : p ≤ q) (w : FreeGroup (X.obj p)),
    equiv q (FreeGroup.map (X.map h) w) = FreeGroup.map (Y.map h) (equiv p w)

/-- Restriction of a presheaf to the upper cone `{q : P // p₀ ≤ q}` (Kripke stage `p₀`). -/
def restrict {P : Type} [PartialOrder P] (p₀ : P) (X : Presheaf P) :
    Presheaf {q : P // p₀ ≤ q} where
  obj q := X.obj q.1
  map _ _ h := X.map h
  map_id q := X.map_id q.1
  map_comp _ _ _ hpq hqr := X.map_comp hpq hqr

/-- Upward-closed subsets of `P` (global truth values in the subobject classifier of `Set^P`). -/
def IsUpwardClosed {P : Type} [PartialOrder P] (U : Set P) : Prop :=
  ∀ ⦃p q : P⦄, p ∈ U → p ≤ q → q ∈ U

/-- Heyting negation of an upward-closed truth value in `Set^P`. -/
def heytingNot {P : Type} [PartialOrder P] (U : Set P) : Set P :=
  {p : P | ∀ q : P, p ≤ q → q ∉ U}

/-- Internal Law of Excluded Middle (Booleanness) for the presheaf topos `Set^P`. -/
def ToposSatisfiesLEM (P : Type) [PartialOrder P] : Prop :=
  ∀ U : Set P, IsUpwardClosed U → ∀ p : P, p ∈ U ∨ p ∈ heytingNot U

/-- Global free-group rank principle in `Set^P`: `F(X) ≅ F(Y)` implies `X ≅ Y`. -/
def FreeGroupRankPrinciple (P : Type) [PartialOrder P] : Prop :=
  ∀ (X Y : Presheaf P), Nonempty (FreeGroupPresheafIso X Y) → Nonempty (PresheafIso X Y)

/-- Finite-stalk free-group rank principle in `Set^P`: restricted to presheaves with finite
stalks. -/
def FiniteFreeGroupRankPrinciple (P : Type) [PartialOrder P] : Prop :=
  ∀ (X Y : Presheaf P), (∀ p, Finite (X.obj p)) → (∀ p, Finite (Y.obj p)) →
    Nonempty (FreeGroupPresheafIso X Y) → Nonempty (PresheafIso X Y)

/-- Internal Kripke validity of the free-group rank principle in `Set^P`: at every stage `p₀`,
`p₀ ⊩ (F(X) ≅ F(Y))` implies `p₀ ⊩ (X ≅ Y)`. -/
def InternalFreeGroupRankPrinciple (P : Type) [PartialOrder P] : Prop :=
  ∀ (p₀ : P) (X Y : Presheaf P),
    Nonempty (FreeGroupPresheafIso (restrict p₀ X) (restrict p₀ Y)) →
      Nonempty (PresheafIso (restrict p₀ X) (restrict p₀ Y))

/-- Over every presheaf topos `Set^P`, the free-group rank principle (global, finite-stalk, or
internal Kripke) holds if and only if `Set^P` satisfies the Law of Excluded Middle. -/
theorem main :
    ∀ (P : Type) [PartialOrder P],
      (FreeGroupRankPrinciple P ↔ ToposSatisfiesLEM P) ∧
      (FiniteFreeGroupRankPrinciple P ↔ ToposSatisfiesLEM P) ∧
      (InternalFreeGroupRankPrinciple P ↔ ToposSatisfiesLEM P) := by
  sorry

end OMA.S_mo_359195
