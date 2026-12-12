import Mathlib

/-!
# Homotopy domination and decomposition of topological spaces

Source: https://mathoverflow.net/questions/429513
Question by M.Ramana (MathOverflow, CC BY-SA). Formalization by @czm111111.

The existence question asks for one X working for every A. The two excluded
families have the degree ranges in the question. The group is unspecified,
so in the exceptional degree there is no restriction. We use the homological
definition of a simply connected Moore space and the homotopy group definition
of an Eilenberg-Mac Lane space, without imposing additional CW hypotheses.

The question concerns ordinary spaces and unbased homotopies. A wedge uses
a choice of basepoint in each summand. We make the product factor nonempty
as required for the projection to admit a section. For any nonempty X this
already follows from the product equivalence.
-/

namespace OMA.S_mo_429513

open scoped ContinuousMap
open AlgebraicTopology

universe u v w

def Dominated (A : Type v) (X : Type u) [TopologicalSpace A] [TopologicalSpace X] : Prop :=
  ∃ (f : C(X, A)) (g : C(A, X)), (f.comp g).Homotopic (ContinuousMap.id A)

def IsMoore (X : Type u) [TopologicalSpace X] : Prop :=
  SimplyConnectedSpace X ∧ ∃ n : ℕ, 2 ≤ n ∧ ∀ i : ℕ, 0 < i → i ≠ n →
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) i).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))

def IsEilenbergMacLane (X : Type u) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧ ∃ n : ℕ, 1 ≤ n ∧ ∀ i : ℕ, 0 < i → i ≠ n →
    ∀ x : X, Subsingleton (HomotopyGroup (Fin i) X x)

/-- The quotient topology on the disjoint sum identifying just the two basepoints. -/
abbrev Wedge {A : Type v} {B : Type w} (a : A) (b : B) :=
  Quot (fun x y : A ⊕ B => x = Sum.inl a ∧ y = Sum.inr b)

def Splits (X : Type u) (A : Type v) [TopologicalSpace X] [TopologicalSpace A] : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B),
    (Nonempty B ∧ Nonempty (X ≃ₕ (A × B))) ∨
    ∃ (a : A) (b : B), Nonempty (X ≃ₕ Wedge a b)

theorem main :
    ∃ (X : Type u) (_ : TopologicalSpace X), ¬ IsMoore X ∧ ¬ IsEilenbergMacLane X ∧
      ∀ (A : Type v) (_ : TopologicalSpace A), Dominated A X ↔ Splits X A := by
  sorry

end OMA.S_mo_429513
