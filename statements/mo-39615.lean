import Mathlib

/-!
# The mapping cylinder of a pullback square

Source: https://mathoverflow.net/questions/39615

Given a topological pullback square
```
  X --g--> Y
  |        |
  q        p
  v        v
  A --f--> B
```
in which `q : X → A` and `p : Y → B` are Hurewicz fibrations, there is an induced
continuous map `m : MappingCyl g → MappingCyl f` between the mapping cylinders.
The question asks whether `m` is necessarily a fibration.
-/

namespace OMA.S_mo_39615

/-- A continuous map `p : C(E, B)` is a Hurewicz fibration if it has the homotopy
lifting property with respect to all topological spaces. -/
def IsHurewiczFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (h₀ : C(Z, E)) (H : C(Z × unitInterval, B)),
    (∀ z : Z, p (h₀ z) = H (z, 0)) →
    ∃ Htilde : C(Z × unitInterval, E),
      (∀ z : Z, Htilde (z, 0) = h₀ z) ∧
      (∀ (z : Z) (t : unitInterval), p (Htilde (z, t)) = H (z, t))

/-- A commutative square `p ∘ g = f ∘ q` is a topological pullback square if the canonical
map `x ↦ (q x, g x)` into the fiber product `{w : A × Y // f w.1 = p w.2}` has a
continuous two-sided inverse. -/
def IsPullbackSquare {A B X Y : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, B)) (g : C(X, Y)) (q : C(X, A)) (p : C(Y, B)) : Prop :=
  (∀ x : X, p (g x) = f (q x)) ∧
  ∃ inv : C({w : A × Y // f w.1 = p w.2}, X),
    (∀ (x : X) (hx : f (q x) = p (g x)), inv ⟨(q x, g x), hx⟩ = x) ∧
    (∀ w : {w : A × Y // f w.1 = p w.2}, q (inv w) = w.1.1 ∧ g (inv w) = w.1.2)

/-- Quotient tag identifying `(a, 1) : A × unitInterval` with `f a : B`. -/
noncomputable def cylTag {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    (A × unitInterval) ⊕ B → (A × {t : unitInterval // t ≠ 1}) ⊕ B
  | .inl (a, t) => by
      classical
      exact if h : t = 1 then .inr (f a) else .inl (a, ⟨t, h⟩)
  | .inr b => .inr b

/-- Setoid on `(A × unitInterval) ⊕ B` generating the mapping cylinder of `f`. -/
noncomputable def cylSetoid {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Setoid ((A × unitInterval) ⊕ B) :=
  Setoid.ker (cylTag f)

/-- The mapping cylinder of `f : C(A, B)`, equipped with the quotient topology from
`(A × unitInterval) ⊕ B`. -/
abbrev MappingCyl {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) : Type :=
  Quotient (cylSetoid f)

/-- Pointwise mapping between cylinder tags induced by a commutative square `p ∘ g = f ∘ q`. -/
def cylTagMap {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] (q : C(X, A)) (p : C(Y, B)) :
    (X × {t : unitInterval // t ≠ 1}) ⊕ Y → (A × {t : unitInterval // t ≠ 1}) ⊕ B
  | .inl (x, t) => .inl (q x, t)
  | .inr y => .inr (p y)

/-- Induced continuous map `MappingCyl g → MappingCyl f` from a commutative square
`p ∘ g = f ∘ q`. -/
noncomputable def inducedCylMap {A B X Y : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, B)) (g : C(X, Y)) (q : C(X, A)) (p : C(Y, B))
    (hcomm : ∀ x : X, p (g x) = f (q x)) :
    C(MappingCyl g, MappingCyl f) where
  toFun := Quotient.lift
    (fun u => Quotient.mk (cylSetoid f) (Sum.map (Prod.map q id) p u))
    (fun u₁ u₂ hu => by
      apply Quotient.sound
      change cylTag f (Sum.map (Prod.map q id) p u₁) =
        cylTag f (Sum.map (Prod.map q id) p u₂)
      have htag : ∀ u : (X × unitInterval) ⊕ Y,
          cylTag f (Sum.map (Prod.map q id) p u) = cylTagMap q p (cylTag g u) := by
        intro u
        cases u with
        | inl xt =>
          rcases xt with ⟨x, t⟩
          dsimp [cylTag, Sum.map, Prod.map]
          by_cases ht : t = 1
          · simp [ht, cylTagMap, hcomm]
          · simp [ht, cylTagMap]
        | inr y => rfl
      rw [htag u₁, htag u₂, hu])
  continuous_toFun :=
    Continuous.quotient_lift
      (continuous_quot_mk.comp ((q.continuous.prodMap continuous_id).sumMap p.continuous)) _

/-- Does the induced map between mapping cylinders of a pullback square of fibrations
always form a Hurewicz fibration? -/
theorem main : ∀ (A B X Y : Type)
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(A, B)) (g : C(X, Y)) (q : C(X, A)) (p : C(Y, B))
    (hpb : IsPullbackSquare f g q p),
    IsHurewiczFibration q →
    IsHurewiczFibration p →
    IsHurewiczFibration (inducedCylMap f g q p hpb.1) := by
  sorry

end OMA.S_mo_39615
